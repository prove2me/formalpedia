-- Prove2me | Theorems.hex_a7.hex_f4.Thm_PI_ScMuExists_UnitaryGroupMassFormula_frame_gram_instance
-- name    : PI.ScMuExists.UnitaryGroupMassFormula.frame_gram_instance
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T05:38:15.388115+00:00
-- url     : https://prove2.me/theorems/a7f477e1-f959-42e3-a863-576d615eb524
-- title:
--   Unitary Group Mass Formula: frame gram instance
-- statement:
--   The Unitary Group Mass Formula construction uses the frame gram instance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MeasureDecomposition/FrameGramInstance.lean#L19-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MeasureDecomposition/FrameGramInstance.lean#L19-L87

import Mathlib
import Definitions.hex_4b.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstDefs
import Definitions.hex_0b.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_HJMulVecGen
import Definitions.hex_74.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_FrameGramInstance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.ScMuExists PI.ScMuExists.UnitaryGroupMassFormula

theorem PI.ScMuExists.UnitaryGroupMassFormula.frame_gram_instance : InstFrameGram := by sorry
