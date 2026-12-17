-- Prove2me | Theorems.hex_d5.hex_c2.Thm_GlobalTheory_PowCurv_goodM_mul
-- name    : GlobalTheory.PowCurv.goodM_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:27:42.410202+00:00
-- url     : https://prove2.me/theorems/d5c2364b-3e2a-522d-8a1f-1acc8aaef575
-- title:
--   Pow Curv: good M mul
-- statement:
--   The Pow Curv construction uses the good M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureMatrixPowProductEntrySmoothDbarClosed.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureMatrixPowProductEntrySmoothDbarClosed.lean#L61-L67

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_d6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarOperatorLocalCalculusComplexFormsStatement
import Definitions.hex_8b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoefficientFormsClosedUnderOperationsStatement
import Definitions.hex_45.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixEvenFormsEntriesSmoothCoefficientStatement
import Definitions.hex_dc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCurvatureMatrixEvenFormsEqZeroStatement
import Definitions.hex_6c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixPowProductEntrySmoothDbarClosed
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
open GlobalTheory GlobalTheory.PowCurv
variable {n : ℕ} {v : V n}
variable {r : Type} [Fintype r] [DecidableEq r]

theorem GlobalTheory.PowCurv.goodM_mul (M N : V n → Matrix r r (Ev n)) (hM : ∀ i j, Good n v (fun x => M x i j))
    (hN : ∀ i j, Good n v (fun x => N x i j)) (i j : r) : Good n v (fun x => (M x * N x) i j) := by sorry
