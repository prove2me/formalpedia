-- Prove2me | Theorems.hex_7e.hex_80.Thm_ChachaPolyBoringssl_internalOk_chacha20_poly1305_sealv_v2_nonce_overlaps_in2
-- name    : ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv_v2_nonce_overlaps_in2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T16:57:33.737701+00:00
-- url     : https://prove2.me/theorems/7e8083c2-f144-56b5-8f0e-4e65574f1541
-- title:
--   chacha20_poly1305_sealv (second edition) with the nonce overlapping the second input
-- statement:
--   The contract of the static C glue `chacha20_poly1305_sealv` (`crypto/cipher/e_chacha20poly1305.cc`, BoringSSL 18d1ab4f, compiled for AArch64), `ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv_v2`, restricted to one shape of its arguments. The judgment is the same `internalOk glueSealvSym` of the second edition's `gSealvSpec (fr "chacha20_poly1305_sealv") repC`. Its precondition gets one more pure fact about the ghost `g` (the last component of `x`) and the entry state: there are exactly two iovecs `[w0, w1]`; the second iovec's input is read from inside the first iovec's output (`g.in2Inside`); the nonce lies inside that output too (`g.nonceAt = .inside`); and some nonce byte `x6 + i` (`i < |nonce|`) has the address `w1.inp + t` of a byte of the second input (`t < |w1.x|`). The postcondition and the out-of-memory, panic and exit outcomes are those of `gSealvSpec`.
--
--   This is the shape `EVP_AEAD_CTX_seal_scatter` passes when `extra_in` lies inside `out` and the nonce also lies inside `out`, overlapping `extra_in`. The general statement is proved as a reduction to its sibling contracts plus this statement. In this shape the second `CRYPTO_chacha_20` call (the extra input past the first key-stream block) reads the nonce and the rest of the second input from overlapping caller memory. `CRYPTO_chacha_20`'s contract cannot take both: a read-write byte cannot be owned twice, and its `nonceIn` admits only a nonce lying wholly inside the call's own buffers. The code itself only reads both, and `CRYPTO_chacha_20` copies the nonce to its stack before its first write.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc (chacha20_poly1305_sealv, the assembly path with two iovecs), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

namespace ChachaPolyBoringssl

open ChachaPolyBoringsslV2

theorem internalOk_chacha20_poly1305_sealv_v2_nonce_overlaps_in2 :
    internalOk glueSealvSym (fun cpu env =>
      let S := gSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env
      { S with
        pre := fun x s0 =>
          let g := x.2.2.2
          ⌜∃ w0 w1, g.vs = [w0, w1] ∧ g.in2Inside = true ∧ g.nonceAt = .inside ∧
            ∃ i t, i < g.nonce.length ∧ t < w1.x.length ∧
              s0.readReg64 .x6 + BitVec.ofNat 64 i = w1.inp + BitVec.ofNat 64 t⌝ ∗ S.pre x s0 }) := by
  sorry

end ChachaPolyBoringssl
