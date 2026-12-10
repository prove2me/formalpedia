-- Prove2me | Theorems.hex_b2.hex_70.Thm_AeadNoLeaksBoringssl_internalOk_chacha20_poly1305_sealv_nonce_overlaps_in2
-- name    : AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_sealv_nonce_overlaps_in2
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-10T17:35:35.332583+00:00
-- url     : https://prove2.me/theorems/b270708b-bd88-5cd1-a39c-5dcd2576875f
-- title:
--   e_chacha20poly1305.cc, chacha20_poly1305_sealv — the case where the nonce overlaps the second input
-- statement:
--   `internalOk glueSealvSym` of `glueSealvSpec` with one more precondition: there are two iovecs, the second input lies inside the first output run (`in2Inside`), the nonce is read inside the buffers, and some byte of the nonce has the same address as some byte of the second input. In the mission's judgment (`internalOk`, bundle `AeadNoLeaksBoringssl_Spec`: for every CPU, environment and hooks with `EnvOk`, at any address).
--
--   This is the part of `internalOk_chacha20_poly1305_sealv` where the nonce and the second input share memory, so they cannot be owned as two separate byte lists; it is a separate step so that the proof of the full contract can be checked in smaller pieces. The conclusion is that of `glueSealvSpec`. Or the process ends for lack of memory, only when there is no room for creating what the error state lacks.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc: chacha20_poly1305_sealv, the shape in which the nonce overlaps the second input

import Definitions.hex_c4.hex_7c.Def_AeadNoLeaksBoringssl_Leaves

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (glueSealvSym)

theorem AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_sealv_nonce_overlaps_in2 :
    internalOk glueSealvSym (fun cpu env =>
      let S := glueSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env
      { S with
        pre := fun x s0 =>
          let g := x.2.2.2.1
          ⌜∃ w0 w1, g.vs = [w0, w1] ∧ g.in2Inside = true ∧ g.nonceAt = .inside ∧
            ∃ i t, i < g.nonce.length ∧ t < w1.x.length ∧
              s0.readReg64 .x6 + BitVec.ofNat 64 i = w1.inp + BitVec.ofNat 64 t⌝ ∗ S.pre x s0 }) := by
  sorry
