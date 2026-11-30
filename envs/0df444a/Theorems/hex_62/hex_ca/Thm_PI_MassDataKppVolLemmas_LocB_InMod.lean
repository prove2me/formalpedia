-- Prove2me | Theorems.hex_62.hex_ca.Thm_PI_MassDataKppVolLemmas_LocB_InMod
-- name    : PI.MassDataKppVolLemmas.LocB_InMod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:15.502405+00:00
-- url     : https://prove2.me/theorems/62ca0779-f4ac-5b18-a5c8-09bcaa9e2717
-- title:
--   Mass Data Kpp Vol Lemmas: Loc B In Mod
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc B In Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocBEOfNatCast.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocBEOfNatCast.lean#L131-L136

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

theorem PI.MassDataKppVolLemmas.LocB_InMod (m : ℕ) (S : Set (VA I)) (a : Af I.F) (hi : a ∈ Formalism.UG.intAd I.F) (v : VA I)
    (hv : InMod I m S v) : InMod I m S (eOf I a • v) := by sorry
