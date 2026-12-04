-- Prove2me | Theorems.hex_63.hex_b6.Thm_ChachaPolyBoringssl_publicOk_open_family_v2
-- name    : ChachaPolyBoringssl.publicOk_open_family_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:27:51.086567+00:00
-- url     : https://prove2.me/theorems/63b6368c-2907-5b6f-82d4-2eab3af1288b
-- title:
--   aead.h, the open functions — openv_detached, openv, open and open_gather decrypt exactly when the RFC 8439 tag matches, or fail with zeroed outputs
-- statement:
--   For each AEAD $k \in \{$`.chacha`, `.xchacha`$\}$, four exports meet their contracts under `publicOk` with the library-state representation `repC` (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition with every byte it owns or reads below $2^{48}$, each returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched, or, when the call fails on a thread that has no error state yet, and for `openv` also whenever it copies its iovec array to the heap, the process ends for lack of memory.
--
--   Common to the four. Ghost: the context (576 bytes $c$, key, tag length $tl$, read-only or owned), the buffers, where the nonce and the AD lie (`ArgAt`), the nonce, the error state $q$ (`ErrQ`: `none` while the thread has none, else `some` of its queue). **Before:** $c$ at `ctx` (`x0`, owned or read-only) with `CtxOk env.pl k key tl c` (the `aead` pointer $k$'s table, `state[0..32)` the 32-byte key, the `tag_len` byte $tl$, $1 \le tl \le 16$); the received tag owned or read-only; the nonce and the AAD each owned or read-only on its own (`own`), or, for `open` and `open_gather`, inside the output region (`inside`: the entry memory holds them there, `ReadInside`); every output and length cell owned; stack arguments as owned 8-byte words at `sp`; `libState repC env q`; all owned or read-only regions disjoint except an input and its output, which are in place, separate, or overlapping (in one owned buffer, at different addresses). For a ciphertext $ct$: the decryption `k.stream key nonce ct` (`chacha20Encrypt key 1 nonce ct` for `.chacha`; under the subkey `xSubkey key nonce` with the nonce `xNonce nonce` for `.xchacha`) and the tag `k.tag key nonce aad ct` (RFC 8439's `aeadTag`, with the same substitution for `.xchacha`); the tag matches when its first $tl$ bytes equal the received tag. `openErr k tl nl tagLen total` is, for `.chacha` in this order, `nl` $\ne 12$: `CIPHER_R_UNSUPPORTED_NONCE_SIZE`; `tagLen` $\ne tl$: `CIPHER_R_BAD_DECRYPT`; `total` $\ge 2^{38} - 64$: `CIPHER_R_TOO_LARGE`; for `.xchacha`, `nl` $\ne 24$ first. After these, a tag that does not match: `CIPHER_R_BAD_DECRYPT`. On every failure `w0` $= 0$ and the error $e$ is pushed (`libPushed repC env q e`); on success `w0` $= 1$ and the error state is still $q$. The context, tag, arrays and stack words, and the nonce and AAD lying on their own, are handed back. For `openv_detached`, `openv` and `open_gather` the contract lists no region an argument may lie `inside`, so `inside` holds there only of an empty nonce or AAD.
--
--   `EVP_AEAD_CTX_openv_detached(ctx, iovec, num_iovec, nonce, nonce_len, in_tag, in_tag_len, aadvec, num_aadvec)` (`ctxOpenvDetachedSpec`, frame 5,488 bytes; `num_aadvec` on the stack):
--   - **Before:** the iovec array at `x1` holding `{out, in, len}` for each of the `x2` iovecs, each with `len` input and `len` output bytes; the AAD array at `x7`; `x4` nonce bytes at `x3`; `x6` $= |t|$ tag bytes $t$ at `x5`.
--   - **After:** with $ct$ the inputs concatenated: its decryption in the outputs cut like the inputs.
--   - **Fails** (`ctxOpenvDetErr`): the input lengths or the AD chunk lengths add up to $2^{64}$ or more (`VecG.Sized` fails; possible only with read-only chunks sharing memory): `CIPHER_R_TOO_LARGE`; $|t| > 320$: `CIPHER_R_UNSUPPORTED_TAG_SIZE`; some iovec's input and output overlap: `CIPHER_R_OUTPUT_ALIASES_INPUT`; then `openErr k tl |nonce| |t| |ct|` and the tag. Every output zero.
--
--   `EVP_AEAD_CTX_openv(ctx, iovec, num_iovec, out_total_bytes, nonce, nonce_len, aadvec, num_aadvec)` (`ctxOpenvSpec`, frame 6,048 bytes):
--   - **Before:** the iovec array at `x1` (`x2` iovecs, as above); the AAD array at `x6` with `x7` chunks; 8 bytes at `out_total_bytes` (`x3`); `x5` nonce bytes at `x4`.
--   - **After:** with the inputs concatenated split into the ciphertext $ct$ (all but the last $tl$ bytes, $|ct| = $ `keep`) and the received tag (the last $tl$): each output holds the decryption of its part of $ct$ and keeps its bytes past the end of $ct$ (`openvOuts`); `keep` at `out_total_bytes`.
--   - **Fails** (`ctxOpenvErr`): the input lengths or the AD chunk lengths add up to $2^{64}$ or more (`VecG.Sized` fails; possible only with read-only chunks sharing memory): `CIPHER_R_TOO_LARGE`; some iovec's input and output overlap: `CIPHER_R_OUTPUT_ALIASES_INPUT`; fewer than $tl$ input bytes: `CIPHER_R_BAD_DECRYPT`; then `openErr k tl |nonce| tl keep` and the tag. When the call copies the iovec array to the heap (`OpenvAllocates`: more than 16 iovecs, none overlapping) and the C library is not reliable (`env.reliable` false), it may instead fail with `ERR_R_MALLOC_FAILURE` (`ERR_LIB_CRYPTO`), the copy not allocated. Every output zero, 0 at `out_total_bytes`.
--
--   `EVP_AEAD_CTX_open(ctx, out, out_len, max_out_len, nonce, nonce_len, in, in_len, ad, ad_len)` (`ctxOpenSpec`, frame 6,144 bytes; `ad`, `ad_len` on the stack):
--   - **Before:** $n$ = `in_len` (`x7`) bytes at `in` (`x6`), the ciphertext $ct$ (the first $n - tl$) followed by the received tag; with $m$ = `max_out_len` (`x3`), an output region at `out` (`x1`) of $m$ bytes, or $\max(n, m)$ in place; overlapping means the first $n - tl$ bytes at `in` and `out` meet; 8 bytes at `out_len` (`x2`); `x5` nonce bytes at `x4`; `ad_len` bytes of AD at `ad`; the nonce and the AD each on its own or inside the output region.
--   - **After:** when the received tag is the first $tl$ bytes of the tag over the nonce, the AD (both as they were on entry) and $ct$: the decryption of $ct$ at `out`, the region's other bytes kept; $n - tl$ at `out_len`.
--   - **Fails** (`ctxOpenErr`): $n < tl$: `CIPHER_R_BAD_DECRYPT`; $m < n - tl$: `CIPHER_R_BUFFER_TOO_SMALL`; overlapping input and output: `CIPHER_R_OUTPUT_ALIASES_INPUT`; then `openErr k tl |nonce| tl (n - tl)` and the tag. The first $m$ bytes at `out` zero (the rest of the region kept), 0 at `out_len`.
--
--   `EVP_AEAD_CTX_open_gather(ctx, out, nonce, nonce_len, in, in_len, in_tag, in_tag_len, ad, ad_len)` (`ctxOpenGatherSpec`, frame 5,584 bytes; `ad`, `ad_len` on the stack):
--   - **Before:** $n$ = `in_len` (`x5`) ciphertext bytes $ct$ at `in` (`x4`) and $n$ output bytes at `out` (`x1`); `x3` nonce bytes at `x2`; `x7` $= |t|$ tag bytes $t$ at `in_tag` (`x6`), on its own (`xAt`; with no region listed, `inside` holds only of an empty tag); `ad_len` bytes of AD at `ad`.
--   - **After:** the decryption of $ct$ at `out`.
--   - **Fails** (`ctxGatherErr`): $|t| > 320$: `CIPHER_R_UNSUPPORTED_TAG_SIZE`; overlapping input and output: `CIPHER_R_OUTPUT_ALIASES_INPUT`; then `openErr k tl |nonce| |t| n` and the tag. $n$ zero bytes at `out`.
--
--   The release build checks only each input against its own output; for `openv_detached` and `openv`, that the nonce, the AAD, the tag and different iovecs do not alias the outputs, which the header requires, is a precondition of the contracts. For `open` and `open_gather` the header constrains only `in` and `out`, and the contracts admit the nonce and the AD inside the output region; `open_gather`'s tag stays apart from `out` (inside it, the code rejects valid messages: ISSUES.md). A ciphertext of $2^{38} - 64$ bytes or more is refused.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (EVP_AEAD_CTX_openv_detached, EVP_AEAD_CTX_openv, EVP_AEAD_CTX_open, EVP_AEAD_CTX_open_gather)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.publicOk_open_family_v2 :
    ∀ k : Kind,
      publicOk "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k) ∧
      publicOk "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k) ∧
      publicOk "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k) ∧
      publicOk "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k) := by
  sorry
