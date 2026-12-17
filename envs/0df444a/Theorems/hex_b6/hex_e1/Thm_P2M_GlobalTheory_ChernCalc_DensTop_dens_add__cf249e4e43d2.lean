-- Prove2me | Theorems.hex_b6.hex_e1.Thm_P2M_GlobalTheory_ChernCalc_DensTop_dens_add__cf249e4e43d2
-- name    : P2M_GlobalTheory_ChernCalc_DensTop_dens_add__cf249e4e43d2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:58:47.699702+00:00
-- url     : https://prove2.me/theorems/b6e11af3-14e9-505b-b942-c07693154999
-- title:
--   P2 M Global Theory Chern Calc Dens Top dens add  cf249e4e43d2: P2 M Global Theory Chern Calc Dens Top dens add  cf249e4e43d2
-- statement:
--   The P2 M Global Theory Chern Calc Dens Top dens add  cf249e4e43d2 construction uses the P2 M Global Theory Chern Calc Dens Top dens add  cf249e4e43d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityComplexFormAevalDzWedgeDzbar.lean#L61-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityComplexFormAevalDzWedgeDzbar.lean#L61-L61

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_c1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPowerHermitianFormDensity
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffEqTensorSquareTopCoefficient
import Definitions.hex_8b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityComplexFormAevalDzWedgeDzbar
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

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
open MvPolynomial
open GlobalTheory.CxForm GlobalTheory.GoodMetric GlobalTheory.CxForm.DensPow GlobalTheory.GrassModel GlobalTheory.GrassModel.TopRead
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.DensTop
variable {n : ℕ}

theorem P2M_GlobalTheory_ChernCalc_DensTop_dens_add__cf249e4e43d2 (x y : Alt n) : dens (x + y) = dens x + dens y := by sorry

alias «GlobalTheory».«ChernCalc».«DensTop».«dens_add'» := P2M_GlobalTheory_ChernCalc_DensTop_dens_add__cf249e4e43d2
