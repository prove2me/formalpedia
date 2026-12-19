-- Prove2me | Theorems.hex_93.hex_c9.Thm_GlobalTheory_UpTie_LeadCount_main
-- name    : GlobalTheory.UpTie.LeadCount.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:15:22.196175+00:00
-- url     : https://prove2.me/theorems/93c95103-edfe-5e4a-a08f-f0669a972710
-- title:
--   Lead Count: main
-- statement:
--   The Lead Count construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/BddMulProd.lean#L46-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/BddMulProd.lean#L46-L138

import Mathlib
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeadingProductsIndependentModuloDeepProducts
import Definitions.hex_da.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardExponentsAndChooseRatioBoundsPair
import Definitions.hex_3b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinrankDomainSpanLeBinomialStatement
import Definitions.hex_74.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BddMulProd
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_d5.hex_ff.Thm_GlobalTheory_JetsPure_main
import Theorems.hex_04.hex_d3.Thm_GlobalTheory_LeadJets_main
import Theorems.hex_a3.hex_bb.Thm_GlobalTheory_LeviFibre_main
import Theorems.hex_6b.hex_fc.Thm_GlobalTheory_QuotientMax_main
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_Shares_LeadDeep_main
import Theorems.hex_4a.hex_7d.Thm_PI_HJP_main
import Theorems.hex_42.hex_9a.Thm_PI_UnitaryGroupMassFormula_HassePresH_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.UpTie
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.UpTie GlobalTheory.UpTie.LeadCount
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.UpTie.LeadCount.main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa), Margins X Xa → deepM X Xa Fl ≤ domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L)) ∧ Fl.δ * (Xa.T - 1).choose (nd X) + Module.finrank ℂ (deepM X Xa Fl) ≤ Module.finrank ℂ (domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L))) := by sorry
