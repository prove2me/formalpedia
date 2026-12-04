-- Prove2me | Theorems.hex_85.hex_97.Thm_P2M_GlobalTheory_T_isFinite_and_surjective_of_formIs__b213c25ad726
-- name    : P2M_GlobalTheory_T_isFinite_and_surjective_of_formIs__b213c25ad726
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:29.798184+00:00
-- url     : https://prove2.me/theorems/8597293f-77a2-52bb-a39b-25d6609ce275
-- title:
--   P2 M Global Theory T is Finite and surjective of form Is  b213c25ad726: P2 M Global Theory T is Finite and surjective of form Is  b213c25ad726
-- statement:
--   The P2 M Global Theory T is Finite and surjective of form Is  b213c25ad726 construction uses the P2 M Global Theory T is Finite and surjective of form Is  b213c25ad726 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteAndSurjectiveOfFormIsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteAndSurjectiveOfFormIsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_73.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteAndSurjectiveOfFormIs
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteAndSurjectiveOfFormIsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV

theorem P2M_GlobalTheory_T_isFinite_and_surjective_of_formIs__b213c25ad726 : Out.Laws → Out.Laws2 → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (M : LB P.A.left) (s : P.A ⟶ P.A), M.IsLB → Out.RelAmple P.A M → FormIs P M s → IsFinite s.left ∧ Surjective s.left := by sorry

alias «GlobalTheory».«T».«isFinite_and_surjective_of_formIs'» := P2M_GlobalTheory_T_isFinite_and_surjective_of_formIs__b213c25ad726
