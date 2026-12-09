-- Prove2me | Theorems.hex_af.hex_8c.Thm_MixedTomoReduction_proposition_2_5
-- name    : MixedTomoReduction.proposition_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:32.995028+00:00
-- url     : https://prove2.me/theorems/af8cc4ae-a5e1-5c0c-8299-cd667300f755
-- title:
--   Partial trace over the purifying registers of $(M\otimes I)\,\mathrm{SWAP}_{AB}$
-- statement:
--   Let $M$ act on $A_1B_1$ ($A$ registers $\mathbb C^d$, $B$ registers $\mathbb C^r$). Then
--   $$\operatorname{tr}_{B_1B_2}\big(M_{A_1B_1}\otimes I_{A_2B_2}\cdot\mathrm{SWAP}_{AB}\big)=\big(\operatorname{tr}_{B_1}(M_{A_1B_1})\otimes I_{A_2}\big)\cdot\mathrm{SWAP}_A,$$
--   where $\mathrm{SWAP}_{AB}$ exchanges $A_1B_1$ with $A_2B_2$ and $\mathrm{SWAP}_A$ exchanges $A_1$ with $A_2$.
--
--   It converts the cross terms of the purified second moment into those of the mixed one (Theorems 1.7 and 6.4).
--
--   Differences from the source: none.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 16, Proposition 2.5

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Proposition 2.5 (p. 16): `tr_{B₁B₂}(M_{A₁B₁} ⊗ I_{A₂B₂} · SWAP_{AB}) = (tr_{B₁}(M) ⊗ I_{A₂}) · SWAP_A`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem proposition_2_5 (d r : ℕ) (M : Op (Fin d × Fin r)) :
    partialTrace 2 (tensor2 M 1 * swapOp (Fin d × Fin r)) =
      tensor2 (traceB1 M) 1 * swapOp (Fin d) := by sorry

end MixedTomoReduction
