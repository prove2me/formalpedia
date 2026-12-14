-- Prove2me | Theorems.hex_65.hex_e5.Thm_ChainMapGadgets_proposition_B_2
-- name    : ChainMapGadgets.proposition_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:27:28.424495+00:00
-- url     : https://prove2.me/theorems/65e59fdf-3f15-5e4a-8d6f-207232c534f4
-- title:
--   Proposition B.2 — characterisation of $\mathrm{Diag}_1(B,A)$ by the inclusions (81), (82)
-- statement:
--   Let $A$, $B$ be CSS codes. A linear map $\zeta_1:(C_1^B)^*\to C_1^A$, i.e. a matrix $\zeta_1\in\mathbb F_2^{n_A\times n_B}$ through the computational bases, lies in $\mathrm{Diag}_1(B,A)$ (there are $\zeta_2\in\mathbb F_2^{r_Z^A\times r_X^B}$, $\zeta_0\in\mathbb F_2^{r_X^A\times r_Z^B}$ with $(H_Z^A)^{\mathsf T}\zeta_2=\zeta_1(H_X^B)^{\mathsf T}$, $H_X^A\zeta_1=\zeta_0H_Z^B$) if and only if $\zeta_1(\operatorname{im}(\partial_1^B)^{\mathsf T})\subseteq\operatorname{im}\partial_2^A$ (81) and $\zeta_1(\ker(\partial_2^B)^{\mathsf T})\subseteq\ker\partial_1^A$ (82).
--
--   Differences from the source:
--   - encoding: $\zeta_1:(C_1^B)^*\to C_1^A$ → a matrix in $\mathbb F_2^{n_A\times n_B}$; $\mathrm{Diag}_1(B,A)$ as $\mathrm{Hom}_1(B^\vee,A)$ with $B^\vee$ written as a CSS code; reason: the paper identifies each qubit space with its dual through the computational basis (p. 31)
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Proposition B.2, p. 31

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Proposition B.2** (arXiv:2607.02482v1, Proposition B.2, p. 31). A linear map
`ζ₁ : (C₁^B)* → C₁^A` (a matrix in `𝔽₂^{n_A × n_B}` through the computational bases) lies in
`Diag₁(B, A)` if and only if `ζ₁(im (∂₁^B)ᵀ) ⊆ im ∂₂^A` (81) and
`ζ₁(ker (∂₂^B)ᵀ) ⊆ ker ∂₁^A` (82), with `∂₁ = H_X`, `∂₂ = H_Zᵀ`, so `(∂₁^B)ᵀ = (H_X^B)ᵀ` and
`(∂₂^B)ᵀ = H_Z^B`.

`Diag₁(B, A)` is `Hom₁(B^∨, A)` (Eq. (79), Definition B.1): `ζ₁` such that
`(H_Z^A)ᵀ ζ₂ = ζ₁ (H_X^B)ᵀ` and `H_X^A ζ₁ = ζ₀ H_Z^B` (Eq. (80)) for some
`ζ₂ ∈ 𝔽₂^{r_Z^A × r_X^B}`, `ζ₀ ∈ 𝔽₂^{r_X^A × r_Z^B}`. -/
theorem proposition_B_2 (A B : CSSCode) (ζ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :
    ζ1 ∈ Diag1 B A ↔
      ((LinearMap.range (mulVecLin B.HXᵀ)).map (mulVecLin ζ1) ≤ A.boundaries ∧
        (LinearMap.ker (mulVecLin (B.HZᵀ)ᵀ)).map (mulVecLin ζ1) ≤ A.cycles) := by sorry

end ChainMapGadgets
