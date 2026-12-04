-- Prove2me | Theorems.hex_c7.hex_27.Thm_GlobalTheory_PDivGroup_rigToLie_bijective_and_dual_rigOfOmega_bijective_of_isEt
-- name    : GlobalTheory.PDivGroup.rigToLie_bijective_and_dual_rigOfOmega_bijective_of_isEt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:12:39.351484+00:00
-- url     : https://prove2.me/theorems/c7275d06-521c-5127-9568-1a7fe0076064
-- title:
--   PDiv Group: rig To Lie bijective and dual rig Of Omega bijective of is Et
-- statement:
--   The PDiv Group construction uses the rig To Lie bijective and dual rig Of Omega bijective of is Et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigToLieBijectiveAndDualRigOfOmegaBijectiveOfIsE.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigToLieBijectiveAndDualRigOfOmegaBijectiveOfIsE.lean#L13-L24

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_57.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonInvariantDifferentialsOfEtaleStatement
import Definitions.hex_cc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigToLieBijectiveAndDualRigOfOmegaBijectiveOfIsE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.rigToLie_bijective_and_dual_rigOfOmega_bijective_of_isEt :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (h : (p : k) = 0)
      (G : PDivGroup p k), G.IsEt →
      Function.Bijective (G.rigToLie h) ∧ Function.Bijective G.dual.rigOfOmega := by sorry
