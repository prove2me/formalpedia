-- Prove2me | Theorems.hex_63.hex_23.Thm_PI_MassDataKppVolLemmas_LocB_smul_mem
-- name    : PI.MassDataKppVolLemmas.LocB_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:41.851499+00:00
-- url     : https://prove2.me/theorems/6323f6dd-f2b8-5a50-acf4-b7cb362a1349
-- title:
--   Mass Data Kpp Vol Lemmas: Loc B smul mem
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc B smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocBEOfNatCast.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocBEOfNatCast.lean#L101-L105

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

theorem PI.MassDataKppVolLemmas.LocB_smul_mem (Λ : Submodule (Formalism.MainNotions.S.IntAf I.F I.E) (Fin I.n → I.E ⊗[I.F] Af I.F))
    (a : Af I.F) (ha : a ∈ Formalism.UG.intAd I.F) {v : Fin I.n → I.E ⊗[I.F] Af I.F} (hv : v ∈ Λ) :
    eOf I a • v ∈ Λ := by sorry
