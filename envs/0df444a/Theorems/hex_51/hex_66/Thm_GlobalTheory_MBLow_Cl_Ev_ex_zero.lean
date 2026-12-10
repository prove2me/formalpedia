-- Prove2me | Theorems.hex_51.hex_66.Thm_GlobalTheory_MBLow_Cl_Ev_ex_zero
-- name    : GlobalTheory.MBLow.Cl.Ev.ex_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T20:44:15.091053+00:00
-- url     : https://prove2.me/theorems/51667e78-44a6-5661-ba91-ea6593916a9a
-- title:
--   Ev: ex zero
-- statement:
--   The Ev construction uses the ex zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvTEqTerm.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvTEqTerm.lean#L19-L22

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_9c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotProductMulVecEqTransposeMulVec
import Definitions.hex_de.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCharBlockPeriodMatrixFourierJacobiExpansion
import Definitions.hex_90.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvTEqTerm
import Theorems.hex_29.hex_6a.Thm_GlobalTheory_CM_HermWeil_ex_zero
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ca.hex_77.Thm_GlobalTheory_KS_TangentAt_ex_zero
import Theorems.hex_42.hex_b9.Thm_GlobalTheory_OriginValue_ex_zero
import Theorems.hex_57.hex_2a.Thm_GlobalTheory_PowUnif_ex_zero
import Theorems.hex_27.hex_6d.Thm_GlobalTheory_SharpObj_ex_zero
import Theorems.hex_76.hex_87.Thm_GlobalTheory_TangentOrigin_ex_zero
import Theorems.hex_77.hex_0f.Thm_GlobalTheory_ThetaClassical_ex_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.Ev
variable {N : NumD ℂ} {g' r g : ℕ} {bX : Module.Basis (Fin r) ℤ N.X} (d : CD N g' r bX)

theorem GlobalTheory.MBLow.Cl.Ev.ex_zero : d.ex 0 = 1 := by sorry
