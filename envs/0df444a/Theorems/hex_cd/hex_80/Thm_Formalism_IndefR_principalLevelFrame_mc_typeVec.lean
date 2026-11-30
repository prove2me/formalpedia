-- Prove2me | Theorems.hex_cd.hex_80.Thm_Formalism_IndefR_principalLevelFrame_mc_typeVec
-- name    : Formalism.IndefR.principalLevelFrame.mc_typeVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:11:00.946179+00:00
-- url     : https://prove2.me/theorems/cd80fbc0-f1c5-5cdb-ae46-5d3695df4d2c
-- title:
--   principal Level Frame: mc type Vec
-- statement:
--   The principal Level Frame construction uses the mc type Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelFrame.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelFrame.lean#L154-L157

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_fc.hex_8f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsFinTyp
import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem Formalism.IndefR.principalLevelFrame.mc_typeVec (l : (Formalism.AUTREP.GAf L n → ℂ) →ₗ[ℂ] ℂ) {J' : Set (Formalism.AUTREP.GAf L n)} {χ' : Formalism.AUTREP.GAf L n → ℂ}
    {f : Formalism.AUTREP.GAf L n → ℂ} (hf : IsTypeVec J' χ' f) : IsTypeVec J' χ' (mc l f) := by sorry
