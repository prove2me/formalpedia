-- Prove2me | Theorems.hex_6d.hex_2a.Thm_PI_MassDataKppVolLemmas_LocB_eOf_natCast
-- name    : PI.MassDataKppVolLemmas.LocB_eOf_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:15.479214+00:00
-- url     : https://prove2.me/theorems/6d2a385f-181d-5694-99f8-86124a2ef022
-- title:
--   Mass Data Kpp Vol Lemmas: Loc B e Of nat Cast
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc B e Of nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocBEOfNatCast.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocBEOfNatCast.lean#L36-L39

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open Formalism.MainNotions.S (AutInst)
open Formalism.L2.SG.HidaSetting
variable (I : AutInst)

theorem PI.MassDataKppVolLemmas.LocB_eOf_natCast (m : ℕ) : eOf I (m : Af I.F) = (m : I.E ⊗[I.F] Af I.F) := by sorry
