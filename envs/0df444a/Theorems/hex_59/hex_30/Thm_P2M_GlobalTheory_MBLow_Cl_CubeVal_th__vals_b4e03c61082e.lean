-- Prove2me | Theorems.hex_59.hex_30.Thm_P2M_GlobalTheory_MBLow_Cl_CubeVal_th__vals_b4e03c61082e
-- name    : P2M_GlobalTheory_MBLow_Cl_CubeVal_th__vals_b4e03c61082e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T20:48:58.48747+00:00
-- url     : https://prove2.me/theorems/5930ab4d-d8fb-5e7b-82d5-3bba049109a5
-- title:
--   P2 M Global Theory MBLow Cl Cube Val th  vals b4e03c61082e: P2 M Global Theory MBLow Cl Cube Val th  vals b4e03c61082e
-- statement:
--   The P2 M Global Theory MBLow Cl Cube Val th  vals b4e03c61082e construction uses the P2 M Global Theory MBLow Cl Cube Val th  vals b4e03c61082e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeValueComplexPointsEqFrameAlternatingProduct.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeValueComplexPointsEqFrameAlternatingProduct.lean#L56-L59

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_02.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_VtfValPullGen
import Definitions.hex_2b.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubeFaceMiddleProjProd
import Definitions.hex_35.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableGen
import Definitions.hex_e0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValueComplexPointsEqFrameAlternatingProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.CubeVal

theorem P2M_GlobalTheory_MBLow_Cl_CubeVal_th__vals_b4e03c61082e : thε ⟨(∅ : Finset (Fin 3))⟩ = -1 ∧ thε ⟨({0} : Finset (Fin 3))⟩ = 1 ∧ thε ⟨({1} : Finset (Fin 3))⟩ = 1 ∧
    thε ⟨({2} : Finset (Fin 3))⟩ = 1 ∧ thε ⟨({0, 1} : Finset (Fin 3))⟩ = -1 ∧ thε ⟨({0, 2} : Finset (Fin 3))⟩ = -1 ∧
    thε ⟨({1, 2} : Finset (Fin 3))⟩ = -1 ∧ thε ⟨({0, 1, 2} : Finset (Fin 3))⟩ = 1 := by sorry

alias «GlobalTheory».«MBLow».«Cl».«CubeVal».«thε_vals» := P2M_GlobalTheory_MBLow_Cl_CubeVal_th__vals_b4e03c61082e
