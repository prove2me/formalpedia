-- Prove2me | Theorems.hex_74.hex_3a.Thm_PI_MassDataKppVolLemmas_Loc_locM_sub_one
-- name    : PI.MassDataKppVolLemmas.Loc_locM_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:24:08.742097+00:00
-- url     : https://prove2.me/theorems/743afac8-ef55-56c6-a3d9-15d4cb78f695
-- title:
--   Mass Data Kpp Vol Lemmas: Loc loc M sub one
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc loc M sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocLocGLInvVal.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocLocGLInvVal.lean#L41-L46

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

theorem PI.MassDataKppVolLemmas.Loc_locM_sub_one (e : A) (M : Matrix n n A) (v : n → A) :
    (locM e M - 1) *ᵥ v = e • ((M - 1) *ᵥ v) := by sorry
