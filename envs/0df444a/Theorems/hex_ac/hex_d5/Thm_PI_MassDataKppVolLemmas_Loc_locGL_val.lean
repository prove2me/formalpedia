-- Prove2me | Theorems.hex_ac.hex_d5.Thm_PI_MassDataKppVolLemmas_Loc_locGL_val
-- name    : PI.MassDataKppVolLemmas.Loc_locGL_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:44:27.780167+00:00
-- url     : https://prove2.me/theorems/acd52561-6745-5d32-ab1c-47dfd72e3739
-- title:
--   Mass Data Kpp Vol Lemmas: Loc loc GL val
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc loc GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocLocGLInvVal.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocLocGLInvVal.lean#L80-L81

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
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
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem PI.MassDataKppVolLemmas.Loc_locGL_val (e : A) (he : e * e = e) (g : GL n A) :
    ((locGL e he g : GL n A) : Matrix n n A) = locM e (g : Matrix n n A) := by sorry
