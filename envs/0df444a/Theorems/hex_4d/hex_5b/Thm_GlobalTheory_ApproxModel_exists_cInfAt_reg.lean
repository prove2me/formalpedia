-- Prove2me | Theorems.hex_4d.hex_5b.Thm_GlobalTheory_ApproxModel_exists_cInfAt_reg
-- name    : GlobalTheory.ApproxModel.exists_cInfAt_reg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:39:07.039834+00:00
-- url     : https://prove2.me/theorems/4d5b4ca4-00c6-5580-8fb1-b4bc1fdf36d1
-- title:
--   Approx Model: exists c Inf At reg
-- statement:
--   The Approx Model construction uses the exists c Inf At reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInducedMetricApproximation.lean#L222-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInducedMetricApproximation.lean#L222-L232

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetricsStatement
import Definitions.hex_75.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedOfPositiveNormsStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedAdelicMetricIdentityStatement
import Definitions.hex_71.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariantStatement
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentMetricFromSectionStatement
import Definitions.hex_52.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundedLocallyIntegrableStatement
import Definitions.hex_80.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerPotentialLocallyIntegrableBoundStatement
import Definitions.hex_36.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothlyStatement
import Definitions.hex_90.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInducedMetricApproximation
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.TrueGeo GlobalTheory.ArInt ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ApproxModel
open GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CoverNorm GlobalTheory.Cartier
variable {D : D7} {O : Setup D} {x : ToroidalCompactificationData O.s} {P : PolOf x O.Φ} {A : SlopeTestRemainingChoices O.Y} {T : Real0 O.Y} {H : Ht O.Y}

theorem GlobalTheory.ApproxModel.exists_cInfAt_reg (hC : O.Core) (h : O.Reads A T H) (hS : ∀ c, (T.F c).Size) (hM : ∀ c, (T.M c).FromSec) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ c σ u y, CInfAt (O.met.reg c σ u t) y := by sorry
