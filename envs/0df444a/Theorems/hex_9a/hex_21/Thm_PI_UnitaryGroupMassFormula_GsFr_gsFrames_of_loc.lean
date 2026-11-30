-- Prove2me | Theorems.hex_9a.hex_21.Thm_PI_UnitaryGroupMassFormula_GsFr_gsFrames_of_loc
-- name    : PI.UnitaryGroupMassFormula.GsFr.gsFrames_of_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:52.581935+00:00
-- url     : https://prove2.me/theorems/9a21854a-cc8b-5d53-b4d5-6e92e06619d3
-- title:
--   Gs Fr: gs Frames of loc
-- statement:
--   The Gs Fr construction uses the gs Frames of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GsFramesOfLoc.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GsFramesOfLoc.lean#L41-L41

import Definitions.hex_9d.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLocal
import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram

theorem PI.UnitaryGroupMassFormula.GsFr.gsFrames_of_loc (hB : LocB) (hA : LocA) : GsFrames := by sorry
