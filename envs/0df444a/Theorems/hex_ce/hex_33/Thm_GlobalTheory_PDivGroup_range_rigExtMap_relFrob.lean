-- Prove2me | Theorems.hex_ce.hex_33.Thm_GlobalTheory_PDivGroup_range_rigExtMap_relFrob
-- name    : GlobalTheory.PDivGroup.range_rigExtMap_relFrob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:17:48.273574+00:00
-- url     : https://prove2.me/theorems/ce332458-38c2-526d-b923-a40fe611efb6
-- title:
--   PDiv Group: range rig Ext Map rel Frob
-- statement:
--   The PDiv Group construction uses the range rig Ext Map rel Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneRanksFieldCharP.lean#L107-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneRanksFieldCharP.lean#L107-L127

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_61.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharP
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open CategoryTheory TensorProduct
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime]
variable (hW : Published.BarsottiTateDieudonne.WittModule) {K : Type} [Field K] (h : (p : K) = 0)
include hW h
omit hW

theorem GlobalTheory.PDivGroup.range_rigExtMap_relFrob (G : PDivGroup p K) :
    LinearMap.range (rigExtMap (relFrob h G)) = Submodule.span K (Set.range (absFrob h G).rig) := by sorry
