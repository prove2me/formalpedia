-- Prove2me | Theorems.hex_90.hex_bb.Thm_GlobalTheory_Shares_Model_exampleEvaluation_span_univ
-- name    : GlobalTheory.Shares.Model.exampleEvaluation_span_univ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:25:24.211478+00:00
-- url     : https://prove2.me/theorems/90bb8cea-9b3d-501d-bbbc-a59d555b7489
-- title:
--   Model: example Evaluation span univ
-- statement:
--   The Model construction uses the example Evaluation span univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L421-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L421-L441

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
open MvPolynomial
variable {D : D7} (B₀ : WeightFamilies.Prov D)
variable {B₀} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X₀ : PJ D B₀ P j) (hj : InR D j)
variable {K : Type} [Field K] (σ : K →+* ℂ)

theorem GlobalTheory.Shares.Model.exampleEvaluation_span_univ (σ : B₀.KO →+* ℂ) (u : WeightFamilies.Wt D j) :
    (exampleEvaluation X₀ hj σ).sp u Set.univ = (homogeneousSubmodule _ ℂ (u.n / 2)).map (fn _).toLinearMap := by sorry
