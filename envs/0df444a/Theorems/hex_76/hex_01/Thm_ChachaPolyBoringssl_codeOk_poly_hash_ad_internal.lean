-- Prove2me | Theorems.hex_76.hex_01.Thm_ChachaPolyBoringssl_codeOk_poly_hash_ad_internal
-- name    : ChachaPolyBoringssl.codeOk_poly_hash_ad_internal
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T01:05:24.074267+00:00
-- url     : https://prove2.me/theorems/76012cef-3eea-59a0-b058-4a6f54175568
-- title:
--   chacha20_poly1305_armv8.pl, .Lpoly_hash_ad_internal — absorbs the zero-padded AAD into the Poly1305 accumulator
-- statement:
--   Total correctness of the assembly routine `.Lpoly_hash_ad_internal` at `hashAdAddr` (320 bytes before `chacha20_poly1305_seal`, the start of the assembly object's text), under `codeOk` (bundle `ChachaPolyBoringssl_AeadSpec`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition with every byte it owns or reads below $2^{48}$, the routine returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. A register contract: the routine takes no arguments in the usual sense and uses no stack. Ghost $(ro, ad)$.
--   - **Before:** `x4` $= |ad|$ and the bytes $ad$ at `x3` (owned or read-only); the Poly1305 key half $r$ = `x16` $+ 2^{64}$`x17` clamped (`clamp r = r`); `x15` $= 1$; the accumulator $h$ = `x8` $+ 2^{64}$`x9` $+ 2^{128}$`x10` with `x10` $\le 4$.
--   - **After:** `x10` $\le 4$, and the accumulator is congruent modulo $2^{130} - 5$ to `accumulate r h (ad ++ pad16 ad)`, RFC 8439's Poly1305 loop over the 16-byte blocks of the AD padded with zeros to a multiple of 16, started from $h$; $ad$ handed back. Every general register except `x3`, `x4` and `x8`–`x14` (`hashAdWrites`) and every vector register except `v20` keeps its entry value, so the kernels still have $r$ in `x16`, `x17`, the constant in `x15`, their own pointers and the ChaCha20 state in the vector registers.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl (.Lpoly_hash_ad_internal)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.codeOk_poly_hash_ad_internal :
    codeOk hashAdAddr (fun _ _ => hashAdSpec) := by
  sorry
