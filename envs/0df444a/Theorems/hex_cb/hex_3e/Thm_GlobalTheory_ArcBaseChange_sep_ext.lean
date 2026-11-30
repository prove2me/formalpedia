-- Prove2me | Theorems.hex_cb.hex_3e.Thm_GlobalTheory_ArcBaseChange_sep_ext
-- name    : GlobalTheory.ArcBaseChange.sep_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:23:50.634567+00:00
-- url     : https://prove2.me/theorems/cb3e355d-a0df-50da-a173-806918db6a45
-- title:
--   Arc Base Change: sep ext
-- statement:
--   The Arc Base Change construction uses the sep ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcGenericFibrePointsBaseChange.lean#L142-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcGenericFibrePointsBaseChange.lean#L142-L162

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

theorem GlobalTheory.ArcBaseChange.sep_ext (hG : IsSemiAbelian G) (hL : L.IsLB) {m : ℕ} {V : Type} (x : V → (Over.mk y ⟶ G))
    (τ : V → L.ι → K) (τ' : V → L.ι → F)
    (h : ∀ s : SecP L (pullback.fst G.hom y) m, (∀ v, HasVal s (fib (x v)) (τ v) 0) → ∀ i, s.f i = 0)
    (s : SecP L (pullback.fst G.hom (spMap (algebraMap K F) ≫ y)) m)
    (hs : ∀ v, HasVal s (fib (toSmall y (algebraMap K F) ≫ x v)) (τ' v) 0) (i) : s.f i = 0 := by sorry
