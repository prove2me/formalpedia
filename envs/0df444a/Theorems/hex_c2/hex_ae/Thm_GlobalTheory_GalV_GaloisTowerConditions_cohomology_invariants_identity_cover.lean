-- Prove2me | Theorems.hex_c2.hex_ae.Thm_GlobalTheory_GalV_GaloisTowerConditions_cohomology_invariants_identity_cover
-- name    : GlobalTheory.GalV.GaloisTowerConditions.cohomology_invariants_identity_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:18:35.002392+00:00
-- url     : https://prove2.me/theorems/c2aeef35-65d4-58ba-b1f7-60c6e06b24f1
-- title:
--   Galois Tower Conditions: cohomology invariants identity cover
-- statement:
--   The Galois Tower Conditions construction uses the cohomology invariants identity cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/SplitsSelfOfIso.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/SplitsSelfOfIso.lean#L82-L92

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_9e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IdTower
import Definitions.hex_c1.hex_7e.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SplitsSelfOfIso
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.GalV GlobalTheory.GalV.GaloisTowerConditions
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]

theorem GlobalTheory.GalV.GaloisTowerConditions.cohomology_invariants_identity_cover (l : ℕ) [Fact l.Prime] (X : Scheme.{0}) (n i : ℤ) :
    IsIso (Sigma.desc (fun g : Unit => pullback.lift ((fun _ : Unit => 𝟙 X) g) (𝟙 X) (by simp)) :
      ∐ (fun _ : Unit => X) ⟶ pullback (𝟙 X) (𝟙 X)) ∧
    (Function.Injective (pullHQ l (sch.map (𝟙 X)) n i) ∧
      LinearMap.range (pullHQ l (sch.map (𝟙 X)) n i) =
        ⨅ g : Unit, LinearMap.ker (pullHQ l (sch.map ((fun _ : Unit => 𝟙 X) g)) n i - LinearMap.id)) := by sorry
