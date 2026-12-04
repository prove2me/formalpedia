-- Prove2me | Theorems.hex_81.hex_1d.Thm_GlobalTheory_FieldSize_exists_base_of_rich
-- name    : GlobalTheory.FieldSize.exists_base_of_rich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:59:11.618482+00:00
-- url     : https://prove2.me/theorems/811d5b99-60b5-5f99-bc78-d583d5023d93
-- title:
--   Field Size: exists base of rich
-- statement:
--   The Field Size construction uses the exists base of rich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsBaseOfRich.lean#L31-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsBaseOfRich.lean#L31-L106

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_ac.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBaseOfRich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.BaseExt
open GlobalTheory GlobalTheory.FieldSize

theorem GlobalTheory.FieldSize.exists_base_of_rich : ∀ (P : Pre) (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Rich P F →
    ∀ S₁ S₂ : Finset ℂ, (∀ z ∈ S₁, IsAlgebraic ℚ z) → (∀ z ∈ S₂, IsAlgebraic ℚ z) →
    ∃ B : Base, B.toPre = P ∧ (∀ z, z ∈ F ↔ ∃ x ∈ B.Ks, B.embLL x = z) ∧
      (∀ z ∈ S₁, ∃ x ∈ B.LL0, B.embLL x = z) ∧ ∀ z ∈ S₂, ∃ x : B.LL, B.embLL x = z := by sorry
