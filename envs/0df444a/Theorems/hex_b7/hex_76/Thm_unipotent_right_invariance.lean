-- Prove2me | Theorems.hex_b7.hex_76.Thm_unipotent_right_invariance
-- name    : unipotent_right_invariance
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:27:19.819042+00:00
-- url     : https://prove2.me/theorems/b7767b86-4db8-5bf5-b682-813168d83a35
-- title:
--   unipotent right invariance: unipotent right invariance
-- statement:
--   The unipotent right invariance construction uses the unipotent right invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/UnipotentRightInvariance.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/UnipotentRightInvariance.lean#L56-L59

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Definitions.hex_95.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_UnipotentRightInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open WlocSk.HM WlocSk.WRI

theorem unipotent_right_invariance : WlocSk.WRightInv := by sorry
