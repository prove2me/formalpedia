-- Prove2me | Theorems.hex_a4.hex_51.Thm_P2M_GlobalTheory_Shares_Low_continuous_eval__d367e2957849
-- name    : P2M_GlobalTheory_Shares_Low_continuous_eval__d367e2957849
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:28.220199+00:00
-- url     : https://prove2.me/theorems/a451c41e-9b0f-576d-8f57-d1424ce81a44
-- title:
--   P2 M Global Theory Shares Low continuous eval  d367e2957849: P2 M Global Theory Shares Low continuous eval  d367e2957849
-- statement:
--   The P2 M Global Theory Shares Low continuous eval  d367e2957849 construction uses the P2 M Global Theory Shares Low continuous eval  d367e2957849 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsNotSmallWhereCombinationsVanish.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsNotSmallWhereCombinationsVanish.lean#L79-L81

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_cb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DomSubsetClosureIsGenFrame
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoordsNoHomogeneousRelationGenericHyperpla
import Definitions.hex_fa.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaFormsNotSmallWhereCombinationsVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Low
open MvPolynomial Filter
variable {K : Type} [Field K] (σ : K →+* ℂ)

theorem P2M_GlobalTheory_Shares_Low_continuous_eval__d367e2957849 {ι : Type} (Q : MvPolynomial ι K) : Continuous fun y : ι → ℂ => eval₂ σ y Q := by sorry

alias «GlobalTheory».«Shares».«Low».«continuous_eval₂» := P2M_GlobalTheory_Shares_Low_continuous_eval__d367e2957849
