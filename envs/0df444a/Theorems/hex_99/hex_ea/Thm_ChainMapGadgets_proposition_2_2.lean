-- Prove2me | Theorems.hex_99.hex_ea.Thm_ChainMapGadgets_proposition_2_2
-- name    : ChainMapGadgets.proposition_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:27:39.345113+00:00
-- url     : https://prove2.me/theorems/99ea2799-2b86-50d8-b65a-d54396658c0c
-- title:
--   Proposition 2.2 — $\gamma_1\in\mathrm{Hom}_1(B,A)$ iff $\gamma_1(\operatorname{im}\partial_2^B)\subseteq\operatorname{im}\partial_2^A$ and $\gamma_1(\ker\partial_1^B)\subseteq\ker\partial_1^A$
-- statement:
--   Let $A$, $B$ be CSS codes. A matrix $\gamma_1\in\mathbb F_2^{n_A\times n_B}$ lies in $\mathrm{Hom}_1(B,A)$ if and only if $\gamma_1(\operatorname{im}\partial_2^B)\subseteq\operatorname{im}\partial_2^A$ (9) and $\gamma_1(\ker\partial_1^B)\subseteq\ker\partial_1^A$ (10), where $\partial_2=H_Z^{\mathsf T}$ and $\partial_1=H_X$.
--
--   Differences from the source: none.
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Proposition 2.2, p. 5

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Proposition 2.2** (arXiv:2607.02482v1, Proposition 2.2, p. 5). A linear map
`γ₁ ∈ 𝔽₂^{n_A × n_B}` lies in `Hom₁(B, A)` if and only if `γ₁(im ∂₂^B) ⊆ im ∂₂^A` (9) and
`γ₁(ker ∂₁^B) ⊆ ker ∂₁^A` (10), with `∂₂ = H_Zᵀ`, `∂₁ = H_X`. -/
theorem proposition_2_2 (A B : CSSCode) (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :
    γ1 ∈ Hom1 B A ↔
      (B.boundaries.map (mulVecLin γ1) ≤ A.boundaries ∧
        B.cycles.map (mulVecLin γ1) ≤ A.cycles) := by sorry

end ChainMapGadgets
