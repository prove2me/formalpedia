-- Prove2me | Theorems.hex_c2.hex_4f.Thm_ChanTomoPT_corollary_7_13
-- name    : ChanTomoPT.corollary_7_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:07.643619+00:00
-- url     : https://prove2.me/theorems/c24f47ae-0bf7-5bcb-b043-d7b0e81bdc7a
-- title:
--   Corollary 7.13 — the n = 2 Weingarten formula for E[tr(UB₁U†A₁UB₂U†A₂)]
-- statement:
--   Let $U\in\mathbb U_d$ be Haar random and $A_1,B_1,A_2,B_2$ complex $d\times d$ matrices. Then $\mathbb E[\operatorname{tr}(UB_1U^\dagger A_1UB_2U^\dagger A_2)]=\frac1{d^2-1}[\operatorname{tr}B_1\operatorname{tr}B_2\operatorname{tr}(A_1A_2)+\operatorname{tr}(B_1B_2)\operatorname{tr}A_1\operatorname{tr}A_2]-\frac1{d(d^2-1)}[\operatorname{tr}(B_1B_2)\operatorname{tr}(A_1A_2)+\operatorname{tr}B_1\operatorname{tr}B_2\operatorname{tr}A_1\operatorname{tr}A_2]$.
--
--   Differences from the source:
--   - reading: no range of d stated → d ≥ 2; reason: the formula divides by d² − 1; at d = 1 the right side is undefined
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Corollary 7.13, p. 72

import Mathlib
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Corollary 7.13** (arXiv:2604.17369v2, Corollary 7.13, p. 72). Let `U ∈ U_d` be Haar random and
`A_1, B_1, A_2, B_2` complex `d × d` matrices. Then
`E[tr(U B_1 U† A_1 U B_2 U† A_2)] =
  (d² − 1)⁻¹ [tr B_1 tr B_2 tr(A_1 A_2) + tr(B_1 B_2) tr A_1 tr A_2]
  − (d(d² − 1))⁻¹ [tr(B_1 B_2) tr(A_1 A_2) + tr B_1 tr B_2 tr A_1 tr A_2]`.

`d ≥ 2` (the formula divides by `d² − 1`). -/
theorem corollary_7_13 (d : ℕ) (hd : 2 ≤ d) (A1 B1 A2 B2 : Matrix (Fin d) (Fin d) ℂ) :
    ∫ U, Matrix.trace ((U : Matrix (Fin d) (Fin d) ℂ) * B1 * star (U : Matrix (Fin d) (Fin d) ℂ) *
        A1 * (U : Matrix (Fin d) (Fin d) ℂ) * B2 * star (U : Matrix (Fin d) (Fin d) ℂ) * A2)
        ∂QAdvFew.PoQOracle.Supplement.haarU (Fin d) =
      1 / ((d : ℂ) ^ 2 - 1) * (B1.trace * B2.trace * (A1 * A2).trace +
          (B1 * B2).trace * A1.trace * A2.trace) -
        1 / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) * ((B1 * B2).trace * (A1 * A2).trace +
          B1.trace * B2.trace * A1.trace * A2.trace) := by sorry

end ChanTomoPT
