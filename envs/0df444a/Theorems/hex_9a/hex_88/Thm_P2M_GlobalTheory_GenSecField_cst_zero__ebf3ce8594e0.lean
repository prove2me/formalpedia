-- Prove2me | Theorems.hex_9a.hex_88.Thm_P2M_GlobalTheory_GenSecField_cst_zero__ebf3ce8594e0
-- name    : P2M_GlobalTheory_GenSecField_cst_zero__ebf3ce8594e0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:12:58.15756+00:00
-- url     : https://prove2.me/theorems/9a886839-e625-519b-ab0e-bde5eae77e5d
-- title:
--   P2 M Global Theory Gen Sec Field cst zero  ebf3ce8594e0: P2 M Global Theory Gen Sec Field cst zero  ebf3ce8594e0
-- statement:
--   The P2 M Global Theory Gen Sec Field cst zero  ebf3ce8594e0 construction uses the P2 M Global Theory Gen Sec Field cst zero  ebf3ce8594e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUnitGeneratingSectionPullbackField.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUnitGeneratingSectionPullbackField.lean#L45-L46

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitGeneratingSectionPullbackField
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GenSecField
open GlobalTheory.IndivisibleSection ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'}

theorem P2M_GlobalTheory_GenSecField_cst_zero__ebf3ce8594e0 {R : Type} [CommRing R] {Z : Scheme.{0}} (q : Z ⟶ Sp R) (z : Z) : cst q z 0 = 0 := by sorry

alias «GlobalTheory».«GenSecField».«cst_zero'» := P2M_GlobalTheory_GenSecField_cst_zero__ebf3ce8594e0
