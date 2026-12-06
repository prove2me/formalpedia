-- Prove2me | Theorems.hex_5b.hex_ef.Thm_GlobalTheory_T_theta_product_orthogonal_sum
-- name    : GlobalTheory.T.theta_product_orthogonal_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:11.663334+00:00
-- url     : https://prove2.me/theorems/5befff56-e223-5347-959b-eb0668de2a91
-- title:
--   T: theta product orthogonal sum
-- statement:
--   The T construction uses the theta product orthogonal sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSumStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSumStatement.lean#L10-L11

import Mathlib
import Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProductOrthogonalSum
import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_56.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProductOrthogonalSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_product_orthogonal_sum : ∀ (g g₁ g₂ : ℕ), g = g₁ + g₂ → ∀ (H : Matrix (Fin g) (Fin g) ℂ) (H₁ : Matrix (Fin g₁) (Fin g₁) ℂ) (H₂ : Matrix (Fin g₂) (Fin g₂) ℂ) (M₁ : Matrix (Fin g₁) (Fin g) ℂ) (M₂ : Matrix (Fin g₂) (Fin g) ℂ), H.PosDef → H₁.PosDef → H₂.PosDef → (∀ z w, HermFrame.form H z w = HermFrame.form H₁ (M₁.mulVec z) (M₁.mulVec w) + HermFrame.form H₂ (M₂.mulVec z) (M₂.mulVec w)) → ∀ (t : ℝ), 0 < t → ∀ (a a' : Fin g₁ → ℂ) (b b' : Fin g₂ → ℂ), HermFrame.form (HermFrame.dualGram ((t : ℂ) • H)) (M₁.transpose.mulVec a + M₂.transpose.mulVec b) (M₁.transpose.mulVec a' + M₂.transpose.mulVec b') = HermFrame.form (HermFrame.dualGram ((t : ℂ) • H₁)) a a' + HermFrame.form (HermFrame.dualGram ((t : ℂ) • H₂)) b b' := by sorry
