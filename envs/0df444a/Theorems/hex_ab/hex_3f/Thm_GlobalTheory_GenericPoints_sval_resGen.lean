-- Prove2me | Theorems.hex_ab.hex_3f.Thm_GlobalTheory_GenericPoints_sval_resGen
-- name    : GlobalTheory.GenericPoints.sval_resGen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:44:49.854678+00:00
-- url     : https://prove2.me/theorems/ab3fbd61-9eb2-57ba-b0b5-5af8ce4ce7ac
-- title:
--   Generic Points: sval res Gen
-- statement:
--   The Generic Points construction uses the sval res Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsChartLoc.lean#L162-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsChartLoc.lean#L162-L172

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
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
open GlobalTheory GlobalTheory.GenericPoints
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]

theorem GlobalTheory.GenericPoints.sval_resGen {R K : Type} [CommRing R] [Field K] [Algebra R K] (G : Over (Sp R)) (L : LB G.left) (k : ℕ)
    (σ : Out.H0 L k) (x : Sp R ⟶ G.left) (y : Sp K ⟶ pullback G.hom (spMap (algebraMap R K)))
    (hy : y ≫ pullback.fst _ _ = spMap (algebraMap R K) ≫ x) {j : L.ι} (hj : ⊤ ≤ x ⁻¹ᵁ L.U j) :
    ArcPts.sval (L := L) (p := pullback.fst G.hom (spMap (algebraMap R K))) (m := k) (resGen G L k σ) y j =
      algebraMap R K (valR x (LB.wchart L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => j)) (σ.f (fun _ => j))) := by sorry
