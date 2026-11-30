-- Prove2me | Theorems.hex_b7.hex_93.Thm_AesGcmDebian_montReduce_clmul_twist_eq_mul
-- name    : AesGcmDebian.montReduce_clmul_twist_eq_mul
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T17:18:27.588341+00:00
-- url     : https://prove2.me/theorems/b793c670-e109-59e5-aae0-cdc985127485
-- title:
--   SP 800-38D §6.3 — OpenSSL's reflected carry-less multiplication by a twisted key computes X • Y
-- statement:
--   For all 128-bit blocks $X$ and $Y$: `montReduce (clmul X (twist Y)) = Sp80038D.mul X Y` (bundles `AesGcmDebian_Spec`, `AesGcmDebian_Ref`). Here `mul` is SP 800-38D's $X \bullet Y$ (Algorithm 1), with a block's leftmost bit $x_0$ the most significant bit of the `BitVec 128`; `twist Y` is $(Y \ll 1) \oplus (\mathrm{msb}(Y) \,?\, \mathtt{0xc2000000000000000000000000000001} : 0)$; `clmul a b` is the 256-bit carry-less product of `a` and `b` read as polynomials over GF(2) with bit $i$ the coefficient of $x^i$; and `montReduce P`, with $Z_0, \dots, Z_3$ the 64-bit limbs of $P$ (lowest first) and $c = \mathtt{0xc200000000000000}$, is $(T_{lo} \otimes c) \oplus (T_{lo} \,\|\, T_{hi}) \oplus (Z_3 \,\|\, Z_2)$ where $T = (Z_0 \,\|\, Z_1) \oplus (Z_0 \otimes c)$ and $\otimes$ is the 64 × 64 carry-less product `Arm64.polyMul` (the semantics' `PMULL`). A statement about blocks only; no code is involved.
-- source:
--   M. Dworkin, Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode (GCM) and GMAC, NIST SP 800-38D, November 2007 (https://doi.org/10.6028/NIST.SP.800-38D), §6.3, Algorithm 1 (pp. 11–12), as computed by crypto/modes/asm/ghashv8-armx.pl (lines 96–103) of OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9)

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem montReduce_clmul_twist_eq_mul (X Y : BitVec 128) :
    montReduce (clmul X (twist Y)) = Sp80038D.mul X Y := by
  sorry

end AesGcmDebian
