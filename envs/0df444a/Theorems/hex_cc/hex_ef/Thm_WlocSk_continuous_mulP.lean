-- Prove2me | Theorems.hex_cc.hex_ef.Thm_WlocSk_continuous_mulP
-- name    : WlocSk.continuous_mulP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:38:25.992109+00:00
-- url     : https://prove2.me/theorems/ccefd2e2-b6b5-5091-8e9d-bd8716af4e21
-- title:
--   Wloc Sk: continuous mul P
-- statement:
--   The Wloc Sk construction uses the continuous mul P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/Unfold.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/Unfold.lean#L112-L117

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_d6.hex_2d.Thm_Formalism_MainNotions_BridgeCSB_continuous_mulP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
variable {k r : ℕ}

theorem WlocSk.continuous_mulP : Continuous (mulP (k := k) (r := r)) := by sorry
