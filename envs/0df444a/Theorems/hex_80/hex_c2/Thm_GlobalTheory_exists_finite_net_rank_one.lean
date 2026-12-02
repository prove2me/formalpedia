-- Prove2me | Theorems.hex_80.hex_c2.Thm_GlobalTheory_exists_finite_net_rank_one
-- name    : GlobalTheory.exists_finite_net_rank_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:07:22.678408+00:00
-- url     : https://prove2.me/theorems/80c26ec9-6db2-5231-8133-ff63279590d3
-- title:
--   Global Theory: exists finite net rank one
-- statement:
--   The Global Theory construction uses the exists finite net rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsNetOfThickPoints.lean#L254-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsNetOfThickPoints.lean#L254-L261

import Mathlib
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetMeetingFibres
import Definitions.hex_90.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstRaisingMemEquivariant
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open Matrix hiding gram
open scoped ComplexConjugate
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open FiniteNet
open ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries (E4)

theorem GlobalTheory.exists_finite_net_rank_one : ∃ (X : DataX E4 1) (la : Wt X.Ψ 1) (P : Frame X.Ψ 1 → ℂ)
    (N : Finset (Frame X.Ψ 1)), P ∈ X.SS la ∧ la ≠ 0 ∧ (∃ x ∈ X.dom, P x ≠ 0) ∧ N.Nonempty ∧
    (∀ y ∈ N, y ∈ X.dom) ∧
    ∀ Q ∈ X.SS la, ∀ x ∈ X.dom, ∃ y ∈ N, X.pnorm la Q x ≤ 4 * X.pnorm la Q y := by sorry
