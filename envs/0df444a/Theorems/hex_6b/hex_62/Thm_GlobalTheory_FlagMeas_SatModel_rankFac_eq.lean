-- Prove2me | Theorems.hex_6b.hex_62.Thm_GlobalTheory_FlagMeas_SatModel_rankFac_eq
-- name    : GlobalTheory.FlagMeas.SatModel.rankFac_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:37:46.347366+00:00
-- url     : https://prove2.me/theorems/6b62ab8d-34bd-547e-a192-6803b43dc1ce
-- title:
--   Sat Model: rank Fac eq
-- statement:
--   The Sat Model construction uses the rank Fac eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L109-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L109-L130

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SatModel
open Formalism.MainNotions.S GlobalTheory.Count

theorem GlobalTheory.FlagMeas.SatModel.rankFac_eq (E : Type) [Field E] [NumberField E] [StarRing E] (M : ℕ) :
    rankFac E (M + 1) = Formalism.HermitianLatticesTheory.massRatioRightSide E (M + 1) *
      (2 * Real.pi ^ (M + 1) / (M.factorial : ℝ) * 2 ^ M) ^ Formalism.HermitianLatticesTheory.fDeg E := by sorry
