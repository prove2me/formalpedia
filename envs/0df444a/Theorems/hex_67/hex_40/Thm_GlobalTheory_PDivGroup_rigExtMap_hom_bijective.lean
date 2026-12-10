-- Prove2me | Theorems.hex_67.hex_40.Thm_GlobalTheory_PDivGroup_rigExtMap_hom_bijective
-- name    : GlobalTheory.PDivGroup.rigExtMap_hom_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:56:11.015557+00:00
-- url     : https://prove2.me/theorems/6740eabb-69c6-52e1-bc29-c1af2f7246e8
-- title:
--   PDiv Group: rig Ext Map hom bijective
-- statement:
--   The PDiv Group construction uses the rig Ext Map hom bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerschiebungFrobeniusKernelRange.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerschiebungFrobeniusKernelRange.lean#L67-L71

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRange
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
open CategoryTheory TensorProduct IsLocalRing
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem GlobalTheory.PDivGroup.rigExtMap_hom_bijective {G H : PDivGroup p R} (e : G ≅ H) :
    Function.Bijective (rigExtMap e.hom) := by sorry
