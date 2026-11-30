-- Prove2me | Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum
-- name    : GlobalTheory.PrincipalDatum.exists_datum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:26:59.468876+00:00
-- url     : https://prove2.me/theorems/b0f4060c-1c5a-5f65-be96-8cf5567e4ded
-- title:
--   Principal Datum: exists datum
-- statement:
--   The Principal Datum construction uses the exists datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L186-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L186-L294

import Mathlib
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ReEqZeroAndImSq
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrincipalDatum
open GlobalTheory.HostModel
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]

theorem GlobalTheory.PrincipalDatum.exists_datum : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (𝔞 : Submodule (𝓞 E) E), 𝔞.FG → 𝔞 ≠ ⊥ → (∀ y : E, y ∈ 𝔞 ↔ ∀ x ∈ 𝔞, ∃ n : ℤ, Algebra.trace ℚ E (x * IsCMField.complexConj E y / (H.rt : E)) = n) → ∃ (D : Datum H) (e : D.La ≃ₗ[𝓞 E] 𝔞), D.p = 1 ∧ D.q = 0 ∧ ∀ x y, ((D.EF x y : ℚ) : ℝ) * H.rt0.im = ((Algebra.trace ℚ E ((e x : E) * IsCMField.complexConj E (e y : E) / (H.rt : E)) : ℚ) : ℝ) * √(H.d) := by sorry
