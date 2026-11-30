-- Prove2me | Theorems.hex_49.hex_7d.Thm_MassDataMassesW_NLev_hA_smul_left
-- name    : MassDataMassesW.NLev.hA_smul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:11:36.665211+00:00
-- url     : https://prove2.me/theorems/497db425-4df5-533e-bb63-4ce8a3ef7b41
-- title:
--   NLev: h A smul left
-- statement:
--   The NLev construction uses the h A smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SigROneTmul.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SigROneTmul.lean#L36-L39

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

theorem MassDataMassesW.NLev.hA_smul_left (y z : VA I) (r : I.E ⊗[I.F] Af I.F) :
    hA I (r • y) z = Formalism.UG.sigR I.cm.sig (Af I.F) r * hA I y z := by sorry
