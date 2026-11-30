-- Prove2me | Theorems.hex_51.hex_33.Thm_GlobalTheory_EtC_ChernSpec_rep_unique
-- name    : GlobalTheory.EtC.ChernSpec.rep_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:50:35.248137+00:00
-- url     : https://prove2.me/theorems/51339229-4d9f-42b7-9488-40572ec2bd8c
-- title:
--   Chern Spec: rep unique
-- statement:
--   The Chern Spec construction uses the rep unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassTateTwistCocycleUniqueNaturalAddi.lean#L28-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassTateTwistCocycleUniqueNaturalAddi.lean#L28-L60

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Definitions.hex_16.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddi
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ChernSpec
open GlobalTheory.EtC.ClsSpec
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.EtC.ChernSpec.rep_unique (q : ℕ) [NeZero q] {E : Spc} (hE : Inv q E) (L : E ⟶ ofCat (glCat 1))
    (γ γ' : Cochain ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2)
    (h0 : ∀ (U : Scheme.{0}) (x : Sx E 0 U), ev γ 0 2 (by simp) U x = 0)
    (h1 : ∀ (U : Scheme.{0}) (x : Sx E 1 U) (v : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L x →
      ev γ 1 1 (by simp) U x = Sec.map ((res _ (tw q 1)).d 0 1) (kumT q U v))
    (h2 : ∀ (U : Scheme.{0}) (x : Sx E 2 U) (v w : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L (x.face 2) →
      w ^ q = lineUnit L (x.face 0) → ev γ 2 0 (by simp) U x = kumT q U v + kumT q U w - kumT q U (v * w))
    (h0' : ∀ (U : Scheme.{0}) (x : Sx E 0 U), ev γ' 0 2 (by simp) U x = 0)
    (h1' : ∀ (U : Scheme.{0}) (x : Sx E 1 U) (v : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L x →
      ev γ' 1 1 (by simp) U x = Sec.map ((res _ (tw q 1)).d 0 1) (kumT q U v))
    (h2' : ∀ (U : Scheme.{0}) (x : Sx E 2 U) (v w : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L (x.face 2) →
      w ^ q = lineUnit L (x.face 0) → ev γ' 2 0 (by simp) U x = kumT q U v + kumT q U w - kumT q U (v * w)) :
    γ = γ' := by sorry
