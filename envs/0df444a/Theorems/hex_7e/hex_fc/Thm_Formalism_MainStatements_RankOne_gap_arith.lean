-- Prove2me | Theorems.hex_7e.hex_fc.Thm_Formalism_MainStatements_RankOne_gap_arith
-- name    : Formalism.MainStatements.RankOne.gap_arith
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:47:32.947002+00:00
-- url     : https://prove2.me/theorems/7efc4752-e707-52a6-9570-0495749f95c0
-- title:
--   Rank One: gap arith
-- statement:
--   The Rank One construction uses the gap arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/FrameBesselBoundOfLargeConstants.lean#L18-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/FrameBesselBoundOfLargeConstants.lean#L18-L99

import Definitions.hex_12.hex_09.Def_CompanionTheory_AutomorphicTheory_RankOneTori_Factor
import Definitions.hex_44.hex_e3.Def_CompanionTheory_AutomorphicTheory_RankOneTori_BeRankScale
import Definitions.hex_17.hex_4c.Def_CompanionTheory_AutomorphicTheory_RankOneTori_NzTranslate
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Definitions.hex_bb.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OneBesselTor
import Definitions.hex_47.hex_68.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KFinOfLowUnitH
import Definitions.hex_f4.hex_bb.Def_CompanionTheory_AutomorphicTheory_RankOneTori_FrameBesselBoundOfLargeConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.FourierDecayAlt Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.L2.SG.Pf.OBT Formalism.BasicNotions
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ}
set_option maxHeartbeats 1600000

theorem Formalism.MainStatements.RankOne.gap_arith (hk : 1 ≤ k) {C : ℝ} (hC : 100 ≤ C) :
    ThreeDimData.GapOK k r (C * ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)) ∧
    Pv.AmpDD.GapCell k r (C * ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)) := by sorry
