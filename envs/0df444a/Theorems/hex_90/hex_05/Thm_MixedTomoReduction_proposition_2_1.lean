-- Prove2me | Theorems.hex_90.hex_05.Thm_MixedTomoReduction_proposition_2_1
-- name    : MixedTomoReduction.proposition_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:32.978811+00:00
-- url     : https://prove2.me/theorems/90051d0d-df5c-5a28-93a1-48002243ca18
-- title:
--   Partial trace preserves the cone of Hermitian squares
-- statement:
--   Let $d,r\ge0$ and identify $\mathbb C^d\otimes\mathbb C^r\cong\mathbb C^D$, $D=dr$; call the $d$-dimensional registers $A$ and the $r$-dimensional registers $B$. If $M_{A_1B_1A_2B_2}\in\mathrm{SoS}(D)$, then
--   $$\operatorname{tr}_{B_1B_2}(M)\in\mathrm{SoS}(d).$$
--
--   This closure property transfers the remainder term of a second-moment formula from the purified system to the original one (proof of Theorem 1.7).
--
--   Differences from the source: none.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 14, Proposition 2.1

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Proposition 2.1 (p. 14): `tr_{B₁B₂}` maps `SoS(dr)` into `SoS(d)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem proposition_2_1 (d r : ℕ) (M : Op (Word (Fin d × Fin r) 2))
    (hM : M ∈ SoS (Fin d × Fin r)) :
    partialTrace 2 M ∈ SoS (Fin d) := by sorry

end MixedTomoReduction
