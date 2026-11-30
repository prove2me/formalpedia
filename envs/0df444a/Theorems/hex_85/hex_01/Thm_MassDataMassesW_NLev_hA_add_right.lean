-- Prove2me | Theorems.hex_85.hex_01.Thm_MassDataMassesW_NLev_hA_add_right
-- name    : MassDataMassesW.NLev.hA_add_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:57:43.483484+00:00
-- url     : https://prove2.me/theorems/8501c4e1-384b-53bd-a597-c24a2e4444b2
-- title:
--   NLev: h A add right
-- statement:
--   The NLev construction uses the h A add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SigROneTmul.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SigROneTmul.lean#L17-L18

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
open MassDataMassesW MassDataMassesW.NLev
variable (I : AutInst)

theorem MassDataMassesW.NLev.hA_add_right (y z z' : VA I) : hA I y (z + z') = hA I y z + hA I y z' := by sorry
