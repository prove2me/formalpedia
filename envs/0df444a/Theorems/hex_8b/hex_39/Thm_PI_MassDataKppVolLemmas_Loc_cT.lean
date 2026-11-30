-- Prove2me | Theorems.hex_8b.hex_39.Thm_PI_MassDataKppVolLemmas_Loc_cT
-- name    : PI.MassDataKppVolLemmas.Loc_cT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:44:24.139317+00:00
-- url     : https://prove2.me/theorems/8b39d617-f676-57c0-8315-050f137099f3
-- title:
--   Mass Data Kpp Vol Lemmas: Loc c T
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocLocGLInvVal.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocLocGLInvVal.lean#L55-L59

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

theorem PI.MassDataKppVolLemmas.Loc_cT (σ : A →+* A) (e : A) (hσ : σ e = e) (M : Matrix n n A) :
    Formalism.UG.cT σ (locM e M) = locM e (Formalism.UG.cT σ M) := by sorry
