-- Prove2me | Theorems.hex_9f.hex_87.Thm_GlobalTheory_MBLow_Cl_CubHol_cubF_mul_prod_fr
-- name    : GlobalTheory.MBLow.Cl.CubHol.cubF_mul_prod_fr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T21:06:34.579687+00:00
-- url     : https://prove2.me/theorems/9f8787d5-a15c-508e-a425-118c3689b529
-- title:
--   Cub Hol: cub F mul prod fr
-- statement:
--   The Cub Hol construction uses the cub F mul prod fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeValueTimesThetaFramesChartGauge.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeValueTimesThetaFramesChartGauge.lean#L44-L58

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubF
import Definitions.hex_e1.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexCubeAbelianPointThetaFaceEqPartialSum
import Definitions.hex_02.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFrameIsUnitAlongSection
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValueTimesThetaFramesChartGauge
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.CubHol
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.CubHol

theorem GlobalTheory.MBLow.Cl.CubHol.cubF_mul_prod_fr {B : NumB ℂ} {g : ℕ} (d : AB B g) (x y z : Fin g → ℂ) :
    cubF d x y z * ∏ I : thK, ((d.fr (wI x y z I) : ℂˣ) : ℂ) ^ thε I = (B.θ (d.ex x) (d.ex y) (d.ex z) : ℂ) := by sorry
