-- Prove2me | Theorems.hex_52.hex_3f.Thm_GlobalTheory_Shares_Low_decay_le
-- name    : GlobalTheory.Shares.Low.decay_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:53:39.462291+00:00
-- url     : https://prove2.me/theorems/523f6a85-7b13-5273-bede-36c5ac801863
-- title:
--   Low: decay le
-- statement:
--   The Low construction uses the decay le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsNotSmallWhereCombinationsVanish.lean#L102-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsNotSmallWhereCombinationsVanish.lean#L102-L169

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (Xa : ArchInM X)

theorem GlobalTheory.Shares.Low.decay_le : ∃ C : ℝ, ∀ x ∈ X.dom, ‖Xa.et x * Xa.th1 x ^ (Xa.i * (Xa.g0 / 2))‖ ^ 2 ≤
    C * (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) * (‖fun j => Xa.w j x‖ ^ (2 * (Xa.i * (Xa.g0 / 2)))) ^ 2 := by sorry
