-- Prove2me | Theorems.hex_a6.hex_98.Thm_GlobalTheory_ArcBaseChange_span_ext
-- name    : GlobalTheory.ArcBaseChange.span_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:23:49.694319+00:00
-- url     : https://prove2.me/theorems/a698f530-168c-5cc4-8b78-4598d4a833d9
-- title:
--   Arc Base Change: span ext
-- statement:
--   The Arc Base Change construction uses the span ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcGenericFibrePointsBaseChange.lean#L164-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcGenericFibrePointsBaseChange.lean#L164-L182

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
variable {K F : Type} [Field K] [Field F] [Algebra K F] {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp K ⟶ S}
  {L : LB G.left}

theorem GlobalTheory.ArcBaseChange.span_ext (hG : IsSemiAbelian G) (hL : L.IsLB) {m : ℕ} {V I : Type} (x : V → (Over.mk y ⟶ G))
    (τ : V → L.ι → K) (φ : I → V → K)
    (h : ∀ s : SecP L (pullback.fst G.hom y) m, ∃ (n : ℕ) (r : Fin n → K) (i : Fin n → I),
      ∀ v, HasVal s (fib (x v)) (τ v) (∑ a, r a * φ (i a) v))
    (s : SecP L (pullback.fst G.hom (spMap (algebraMap K F) ≫ y)) m) :
    ∃ (n : ℕ) (r : Fin n → F) (i : Fin n → I), ∀ v, HasVal s (fib (toSmall y (algebraMap K F) ≫ x v))
      (fun j => algebraMap K F (τ v j)) (∑ a, r a * algebraMap K F (φ (i a) v)) := by sorry
