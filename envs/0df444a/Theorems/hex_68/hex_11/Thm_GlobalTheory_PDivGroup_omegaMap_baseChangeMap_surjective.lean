-- Prove2me | Theorems.hex_68.hex_11.Thm_GlobalTheory_PDivGroup_omegaMap_baseChangeMap_surjective
-- name    : GlobalTheory.PDivGroup.omegaMap_baseChangeMap_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:06:39.103374+00:00
-- url     : https://prove2.me/theorems/6811d805-68d4-5db6-8e9c-6e99263ea454
-- title:
--   PDiv Group: omega Map base Change Map surjective
-- statement:
--   The PDiv Group construction uses the omega Map base Change Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L152-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L152-L164

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_a3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] (h : (p : K) = 0) {G H : PDivGroup p K}
  (f : G ⟶ H)
include h

theorem GlobalTheory.PDivGroup.omegaMap_baseChangeMap_surjective (R' : Type) [CommRing R'] [Algebra K R']
    (hf : Function.Surjective (omegaMap G H f)) :
    Function.Surjective (omegaMap _ _ (baseChangeMap R' f)) := by sorry
