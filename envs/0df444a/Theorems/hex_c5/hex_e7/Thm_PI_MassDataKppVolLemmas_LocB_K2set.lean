-- Prove2me | Theorems.hex_c5.hex_e7.Thm_PI_MassDataKppVolLemmas_LocB_K2set
-- name    : PI.MassDataKppVolLemmas.LocB_K2set
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:40.049227+00:00
-- url     : https://prove2.me/theorems/c5e76626-a1c4-5b2f-8610-c91f90d5f826
-- title:
--   Mass Data Kpp Vol Lemmas: Loc B K2set
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc B K2set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocBEOfNatCast.lean#L138-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocBEOfNatCast.lean#L138-L154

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

theorem PI.MassDataKppVolLemmas.LocB_K2set {r k : ℕ} (g : ℕ) (e0 : Fin r → VA I) (z0 : VA I) (β : Fin k → VA I)
    (a : Af I.F) (ha : a * a = a) (hi : a ∈ Formalism.UG.intAd I.F) (x : I.Gf) (hx : x ∈ K2set I g e0 z0 β) :
    locG I a x ∈ K2set I g e0 z0 β := by sorry
