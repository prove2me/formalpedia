-- Prove2me | Theorems.hex_a5.hex_a4.Thm_UnitaryProducts_PaperProof_fact_adjoint
-- name    : UnitaryProducts.PaperProof.fact_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:21.720295+00:00
-- url     : https://prove2.me/theorems/a5a4fd14-fed9-569b-8c1c-178f376378e9
-- title:
--   Paper Proof: fact adjoint
-- statement:
--   Adjoint identities used in Lemma A.1: the three adjoint identities, with complex linearity,
--   scalar-shift invariance, both operator-norm bounds, the telescoped difference of powers,
--   and the derivative of the exponentially conjugated path. The power identity also holds
--   for `n = 0`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FactAdjoint.lean#L57-L86
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FactAdjoint.lean#L57-L86

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Real Complex Set UnitaryProducts.Corrector
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.fact_adjoint [NeZero d] (X X₁ Ω : 𝕄) (hΩ : Ω.IsHermitian) {w : ℝ}
    (hw : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (n : ℕ) :
    ((∀ A B : 𝕄, adL (A + B) = adL A + adL B) ∧
      (∀ (c : ℂ) (A : 𝕄), adL (c • A) = c • adL A) ∧
      (∀ μ : ℂ, adL (X + μ • 1) = adL X) ∧
      ‖adL X‖ ≤ 2 * ‖X‖ ∧ ‖adL Ω‖ ≤ w) ∧
    (adL X₁ ^ n - adL X ^ n =
      ∑ k ∈ Finset.range n, adL X₁ ^ k * adL (X₁ - X) * adL X ^ (n - 1 - k)) ∧
    (∀ (Y : ℝ → 𝕄) (Y' : 𝕄) (t : ℝ), HasDerivAt Y Y' t →
      HasDerivAt (fun s ↦ evol Ω (-s) * Y s * evol Ω s)
        (evol Ω (-t) * (Y' + I • adL Ω (Y t)) * evol Ω t) t) := by sorry
