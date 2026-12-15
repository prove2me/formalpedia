-- Prove2me | Theorems.hex_d6.hex_50.Thm_UnifiedStrongConverse_lemma_10
-- name    : UnifiedStrongConverse.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:42.378603+00:00
-- url     : https://prove2.me/theorems/d6507820-004b-57da-b747-ccae30a74bf0
-- title:
--   Lemma 10 — $|Y_2|\,\mathrm{Tr}_{Y_2}\psi^{XY_1Y_2}$ is a projector for a maximally entangled $\psi$
-- statement:
--   Let $|\psi\rangle^{XY_1Y_2}=(|Y_1||Y_2|)^{-1/2}\sum_{i_1,i_2}|i_1i_2\rangle_X|i_1i_2\rangle_{Y_1Y_2}$ with $|X|\ge|Y_1||Y_2|$, where $\{|i_1i_2\rangle_X\}$ is any orthonormal family in $H_X$ and $\{|i_1i_2\rangle_{Y_1Y_2}\}$ any orthonormal basis of $H_{Y_1}\otimes H_{Y_2}$. Then $|Y_2|\rho^{XY_1}$ is a projector ($P^2=P=P^\dagger$), $\rho^{XY_1}=\mathrm{Tr}_{Y_2}\psi^{XY_1Y_2}$.
--
--   Differences from the source:
--   - reading: $\{|i_1i_2\rangle_X\}$ "any orthonormal bases in $H_X$" with $|X|\ge|Y_1||Y_2|$ → an orthonormal family of $|Y_1||Y_2|$ vectors in $H_X$; reason: only $|Y_1||Y_2|$ vectors are indexed; a basis only when $|X|=|Y_1||Y_2|$
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Lemma 10, p. 21, Eq. (A33)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Lemma 10** (arXiv:1205.1712v3, Lemma 10, p. 21, Eq. (A33)). Let
`|ψ⟩^{XY₁Y₂} = (|Y₁||Y₂|)^{-1/2} Σ_{i₁,i₂} |i₁i₂⟩_X |i₁i₂⟩_{Y₁Y₂}` with `|X| ≥ |Y₁||Y₂|`, where
`{|i₁i₂⟩_X}` is any orthonormal family in `H_X` and `{|i₁i₂⟩_{Y₁Y₂}}` any orthonormal basis of
`H_{Y₁} ⊗ H_{Y₂}`. Then `|Y₂| ρ^{XY₁}` is a projector, `ρ^{XY₁} = Tr_{Y₂} ψ^{XY₁Y₂}`. -/
theorem lemma_10 {X Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype Y₁] [DecidableEq Y₁]
    [Fintype Y₂] [DecidableEq Y₂] (hcard : Fintype.card Y₁ * Fintype.card Y₂ ≤ Fintype.card X)
    (e : Y₁ × Y₂ → X → ℂ) (he : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (f : Y₁ × Y₂ → Y₁ × Y₂ → ℂ) (hf : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0) :
    let ψ : (X × Y₁) × Y₂ → ℂ := fun z =>
      ((Real.sqrt (Fintype.card Y₁ * Fintype.card Y₂ : ℝ))⁻¹ : ℂ) *
        ∑ i, e i z.1.1 * f i (z.1.2, z.2)
    let P : Matrix (X × Y₁) (X × Y₁) ℂ := (Fintype.card Y₂ : ℂ) • ptrB (pureState ψ)
    P * P = P ∧ Pᴴ = P := by sorry

end UnifiedStrongConverse
