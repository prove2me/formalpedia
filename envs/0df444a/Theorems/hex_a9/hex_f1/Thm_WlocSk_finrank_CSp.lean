-- Prove2me | Theorems.hex_a9.hex_f1.Thm_WlocSk_finrank_CSp
-- name    : WlocSk.finrank_CSp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:20.285949+00:00
-- url     : https://prove2.me/theorems/a9f1bb69-588f-5310-a6e0-a473dc537121
-- title:
--   Wloc Sk: finrank CSp
-- statement:
--   The Wloc Sk construction uses the finrank CSp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/OpnContinuous.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/OpnContinuous.lean#L86-L88

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_0c.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_OpnContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Matrix
open scoped ENNReal
open WlocSk
attribute [local instance] WlocSk.instAlgCLM
attribute [local instance] WlocSk.instModCLM

theorem WlocSk.finrank_CSp (m d : ℕ) : Module.finrank ℝ (CSp m d) = 2 * m + d := by sorry
