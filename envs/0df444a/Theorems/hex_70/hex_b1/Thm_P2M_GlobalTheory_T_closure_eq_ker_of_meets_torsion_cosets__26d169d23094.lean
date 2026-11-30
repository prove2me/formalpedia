-- Prove2me | Theorems.hex_70.hex_b1.Thm_P2M_GlobalTheory_T_closure_eq_ker_of_meets_torsion_cosets__26d169d23094
-- name    : P2M_GlobalTheory_T_closure_eq_ker_of_meets_torsion_cosets__26d169d23094
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:51.436947+00:00
-- url     : https://prove2.me/theorems/70b10a5b-7880-5bd4-baa4-5b5119c2c1ae
-- title:
--   P2 M Global Theory T closure eq ker of meets torsion cosets  26d169d23094: P2 M Global Theory T closure eq ker of meets torsion cosets  26d169d23094
-- statement:
--   The P2 M Global Theory T closure eq ker of meets torsion cosets  26d169d23094 construction uses the P2 M Global Theory T closure eq ker of meets torsion cosets  26d169d23094 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosureEqKerOfMeetsTorsionCosetsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosureEqKerOfMeetsTorsionCosetsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureEqKerOfMeetsTorsionCosets
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_22.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureEqKerOfMeetsTorsionCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory

theorem P2M_GlobalTheory_T_closure_eq_ker_of_meets_torsion_cosets__26d169d23094 : ∀ (I X : Type) [AddCommGroup X] [Module.Free ℤ X] (n J M : ℕ), n ≠ 0 → 2 ≤ J → M = n ^ J → ∀ (yy : (I → ZMod M) →+ X ⧸ (nsmulAddMonoidHom M : X →+ X).range), Function.Surjective yy → ∀ Z : Set (I → ZMod M), Z ⊆ yy.ker → (∀ a ∈ yy.ker, ∃ b, n • b = 0 ∧ a + b ∈ Z) → AddSubgroup.closure Z = yy.ker := by sorry

alias «GlobalTheory».«T».«closure_eq_ker_of_meets_torsion_cosets'» := P2M_GlobalTheory_T_closure_eq_ker_of_meets_torsion_cosets__26d169d23094
