-- Prove2me | Theorems.hex_54.hex_19.Thm_ModelDimension_Tan_pt_sum
-- name    : ModelDimension.Tan.pt_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:27:00.900637+00:00
-- url     : https://prove2.me/theorems/5419db25-ba0f-5ff5-8a97-d793d0fbca48
-- title:
--   Tan: pt sum
-- statement:
--   The Tan construction uses the pt sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L100-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L100-L111

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {F : Type} [CommRing F]

theorem ModelDimension.Tan.pt_sum {x : Spec (CommRingCat.of F) ⟶ X} {Li : Type} [AddCommGroup Li] [Module F Li]
    (M : LieModel G x Li) {r : ℕ} (g : Fin r → Li) : M.pt (∑ i, g i) = (List.ofFn fun i => M.pt (g i)).prod := by sorry
