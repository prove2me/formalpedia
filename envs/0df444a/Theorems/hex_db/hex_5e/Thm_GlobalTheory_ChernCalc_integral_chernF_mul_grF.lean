-- Prove2me | Theorems.hex_db.hex_5e.Thm_GlobalTheory_ChernCalc_integral_chernF_mul_grF
-- name    : GlobalTheory.ChernCalc.integral_chernF_mul_grF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:09:02.624782+00:00
-- url     : https://prove2.me/theorems/db5e47e0-89ce-5763-96fb-a20221a5513f
-- title:
--   Chern Calc: integral chern F mul gr F
-- statement:
--   The Chern Calc construction uses the integral chern F mul gr F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsEqEsymmGradedFormsFlag.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsEqEsymmGradedFormsFlag.lean#L39-L50

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFieldDbarCohomologousTwoConnectionsStatement
import Definitions.hex_20.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRealPolyEqOfDbarCohomologousStatement
import Definitions.hex_3d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFlagGradedLineChernFormsSmoothDbarClosedStatement
import Definitions.hex_3d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramConnectionPairGramLowerTriangularFactorStatement
import Definitions.hex_a8.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTriangularConnectionEqEsymmGradedStatement
import Definitions.hex_3c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormsEqEsymmGradedFormsFlag
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernCalc

theorem GlobalTheory.ChernCalc.integral_chernF_mul_grF : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (ι : Type) [Finite ι] (m : ι → ℕ) (E : Fr (ratOf X) m m) (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ), IsMetricFr E H → ∀ (R : MvPolynomial (ι × ℕ) ℝ) (Q : MvPolynomial (Root m) ℝ), (atlas X σ).integral (evalF (atlas X σ) (chernF E H) R * evalF (atlas X σ) (grF E H) Q) = (atlas X σ).integral (evalF (atlas X σ) (grF E H) (chernRoots m R * Q)) := by sorry
