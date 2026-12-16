-- Prove2me | Theorems.hex_ce.hex_66.Thm_GlobalTheory_PDivGroup_vecExtMap_surjective_of_omegaMap_bijective
-- name    : GlobalTheory.PDivGroup.vecExtMap_surjective_of_omegaMap_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:06:51.784404+00:00
-- url     : https://prove2.me/theorems/ce663fc8-e689-5e5c-95df-3536c04eca12
-- title:
--   PDiv Group: vec Ext Map surjective of omega Map bijective
-- statement:
--   The PDiv Group construction uses the vec Ext Map surjective of omega Map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L232-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L232-L243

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
omit h hp

theorem GlobalTheory.PDivGroup.vecExtMap_surjective_of_omegaMap_bijective (hW : Published.BarsottiTateDieudonne.WittModule)
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G H : PDivGroup p K) (f : G ⟶ H)
    (h₁ : Function.Surjective (f.app 1)) (h₂ : Function.Bijective (omegaMap G H f)) :
    Function.Surjective (vecExtMap f) := by sorry
