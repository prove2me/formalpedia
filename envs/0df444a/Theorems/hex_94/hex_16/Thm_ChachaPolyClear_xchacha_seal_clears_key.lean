-- Prove2me | Theorems.hex_94.hex_16.Thm_ChachaPolyClear_xchacha_seal_clears_key
-- name    : ChachaPolyClear.xchacha_seal_clears_key
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-17T15:57:34.823482+00:00
-- url     : https://prove2.me/theorems/9416b2ee-7679-5421-957d-642792f42dd3
-- title:
--   XChaCha20-Poly1305 EVP_AEAD_CTX_seal leaves no trace of the key in memory (false: the HChaCha20 subkey stays on the stack)
-- statement:
--   One call of BoringSSL's `EVP_AEAD_CTX_seal(ctx, out, out_len, max_out_len, nonce, nonce_len, in, in_len, ad, ad_len)` on an XChaCha20-Poly1305 context leaves nothing in memory that depends on the context's key, apart from its outputs.
--
--   Take two calls entered in the same way: the same arguments, the same memory and the same registers, except that the two contexts hold different 32-byte keys. When both return, their memories agree at every byte except the `max_out_len` bytes at `out` and the 8-byte cell `*out_len`. That includes the stack below the stack pointer, which the caller no longer holds.
--
--   The code is the executable `ChachaPolyCt.scriptElf` (BoringSSL at commit 18d1ab4f with musl 1.2.5, statically linked for AArch64), run on the semantics `Arm64.Program.linux`.
--
--   *Formalization note.* The calls are entered as the executable's callers enter them (`CallEntry`):
--   - the image is loaded;
--   - the stack pointer is 16-byte aligned, with 32768 bytes of read-write stack below it;
--   - the return address is one of the executable's call sites of `EVP_AEAD_CTX_seal`.
--
--   The arguments are valid (`SealArgsOk`):
--   - `nonce_len = 24`;
--   - `in_len + 16 ≤ max_out_len`, and the lengths are below the code's limits;
--   - each buffer is readable or read-write as its role requires, below $2^{48}$, off the image and off the stack the call may use;
--   - `out` either equals `in` or is disjoint from it, and the outputs are disjoint from the other arguments.
--
--   The context (`XChachaCtxAt`) is a 576-byte `EVP_AEAD_CTX` as `EVP_AEAD_CTX_init` leaves it for `EVP_aead_xchacha20_poly1305()` with the default tag length 16.
--
--   The two entry states agree everywhere except at the key bytes (`LowEq (Secrets.memOnly (CtxKey ctx))`). The conclusion (`ClearedExcept`) compares memory, permissions, `sp`, `pc`, the general registers `x19`–`x30` and the low halves of `v8`–`v15`. Caller-saved registers and the flags are out of scope. The outputs are excepted whole, though only their written part depends on the key.
--
--   *Status.* This statement is false, and it is published with its disproof. `aead_xchacha20_poly1305_sealv` (`crypto/cipher/e_chacha20poly1305.cc`) derives the HChaCha20 subkey `derived_key[32]` from the key and the first 16 nonce bytes into its stack frame, and returns without cleansing it. The subkey is the ChaCha20-Poly1305 key for every message sealed under the same first 16 nonce bytes. After the call, the 32 bytes at the method's entry stack pointer minus `0x80` still hold it, so two runs with different keys leave different bytes there.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), linked with musl 1.2.5 into the AArch64 executable ChachaPolyCt.scriptElf, crypto/fipsmodule/cipher/aead.cc.inc, EVP_AEAD_CTX_seal on an XChaCha20-Poly1305 context (aead_xchacha20_poly1305_sealv, crypto/cipher/e_chacha20poly1305.cc): secret clearing of the key apart from the outputs (false; disproved)

import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call

open Arm64 ChachaPolyCt ChachaPolyClear

theorem ChachaPolyClear.xchacha_seal_clears_key :
    ∀ (s₁ s₂ : State) (k₁ k₂ : List (BitVec 8)),
      CallEntry sealAddr 32768 s₁ → CallEntry sealAddr 32768 s₂ →
      SealArgsOk 32768 s₁ → SealArgsOk 32768 s₂ →
      XChachaCtxAt (s₁.regs.read 0) k₁ s₁ → XChachaCtxAt (s₂.regs.read 0) k₂ s₂ →
      Arm64Ct.LowEq (Secrets.memOnly (CtxKey (s₁.regs.read 0))) s₁ s₂ →
      ∀ s₁' s₂' tr₁ tr₂,
        Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₁) s₁ s₁' tr₁ →
        Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₂) s₂ s₂' tr₂ →
        ClearedExcept (fun a => InRange (s₁.regs.read 1) (s₁.regs.read 3).toNat a ∨
          InRange (s₁.regs.read 2) 8 a) s₁' s₂' := by
  sorry
