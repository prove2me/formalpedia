-- Prove2me | Theorems.hex_4f.hex_7e.Thm_WlocSk_opn_continuous
-- name    : WlocSk.opn_continuous
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:27:15.198319+00:00
-- url     : https://prove2.me/theorems/4f7e85b0-8243-5d19-8c64-d001149a66ce
-- title:
--   Wloc Sk: opn continuous
-- statement:
--   The Wloc Sk construction uses the opn continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/OpnContinuous.lean#L73-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/OpnContinuous.lean#L73-L84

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

theorem WlocSk.opn_continuous (k r : ℕ) :
    Continuous fun m : Formalism.QuantumDeterminants.Mt k r => Formalism.L2.SG.WuDecay.opn (Matrix.of m) := by sorry
