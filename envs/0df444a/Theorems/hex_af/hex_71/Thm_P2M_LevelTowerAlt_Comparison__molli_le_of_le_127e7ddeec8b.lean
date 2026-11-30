-- Prove2me | Theorems.hex_af.hex_71.Thm_P2M_LevelTowerAlt_Comparison__molli_le_of_le_127e7ddeec8b
-- name    : P2M_LevelTowerAlt_Comparison__molli_le_of_le_127e7ddeec8b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:10:07.143948+00:00
-- url     : https://prove2.me/theorems/af71ffd1-31b8-5328-a9ca-d72ece563acc
-- title:
--   P2 M Level Tower Alt Comparison  molli le of le 127e7ddeec8b: P2 M Level Tower Alt Comparison  molli le of le 127e7ddeec8b
-- statement:
--   The P2 M Level Tower Alt Comparison  molli le of le 127e7ddeec8b construction uses the P2 M Level Tower Alt Comparison  molli le of le 127e7ddeec8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MolliLeOfLe.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MolliLeOfLe.lean#L14-L28

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_bd.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBounds
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_e9.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncTransfer
import Definitions.hex_a4.hex_df.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MolliLeOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open ReciprocityTheory.AnForm.A (Mollifier molli coordDiv)
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂

theorem P2M_LevelTowerAlt_Comparison__molli_le_of_le_127e7ddeec8b {D : ℕ} (ρ : Mollifier D) {U : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ}
    (hU : IsOpen U) (hφ : ReciprocityTheory.AnForm.A.IsPsh U φ) {t c : ℝ} (ht : 0 < t) {z : Fin D → ℂ}
    (hz : closedBall z t ⊆ U) (hc : ∀ y ∈ closedBall z t, φ y ≤ c) : molli ρ t φ z ≤ c := by sorry

alias «LevelTowerAlt».«Comparison₂».«molli_le_of_le» := P2M_LevelTowerAlt_Comparison__molli_le_of_le_127e7ddeec8b
