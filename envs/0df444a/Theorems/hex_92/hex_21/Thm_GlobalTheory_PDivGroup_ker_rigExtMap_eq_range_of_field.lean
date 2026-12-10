-- Prove2me | Theorems.hex_92.hex_21.Thm_GlobalTheory_PDivGroup_ker_rigExtMap_eq_range_of_field
-- name    : GlobalTheory.PDivGroup.ker_rigExtMap_eq_range_of_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:11:23.386873+00:00
-- url     : https://prove2.me/theorems/92218054-04a7-538e-9cef-c5bc6325b5a6
-- title:
--   PDiv Group: ker rig Ext Map eq range of field
-- statement:
--   The PDiv Group construction uses the ker rig Ext Map eq range of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneRanksFieldCharP.lean#L89-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneRanksFieldCharP.lean#L89-L103

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_61.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharP
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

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

theorem GlobalTheory.PDivGroup.ker_rigExtMap_eq_range_of_field {G H : PDivGroup p K} {f : G ⟶ H} {g : H ⟶ G}
    (hf : f ≫ g = (p : ℤ_[p]) • 𝟙 G) (hg : g ≫ f = (p : ℤ_[p]) • 𝟙 H) :
    LinearMap.ker (rigExtMap f) = LinearMap.range (rigExtMap g) := by sorry
