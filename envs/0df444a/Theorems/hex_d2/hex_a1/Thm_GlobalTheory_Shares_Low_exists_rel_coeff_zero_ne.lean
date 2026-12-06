-- Prove2me | Theorems.hex_d2.hex_a1.Thm_GlobalTheory_Shares_Low_exists_rel_coeff_zero_ne
-- name    : GlobalTheory.Shares.Low.exists_rel_coeff_zero_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:53:55.23848+00:00
-- url     : https://prove2.me/theorems/d2a1e1eb-be0d-5477-8c20-49df073ddfa2
-- title:
--   Low: exists rel coeff zero ne
-- statement:
--   The Low construction uses the exists rel coeff zero ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsNotSmallWhereCombinationsVanish.lean#L43-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsNotSmallWhereCombinationsVanish.lean#L43-L77

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_cb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DomSubsetClosureIsGenFrame
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoordsNoHomogeneousRelationGenericHyperpla
import Definitions.hex_fa.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaFormsNotSmallWhereCombinationsVanish
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.Shares.Low.exists_rel_coeff_zero_ne {Y : Type} {n : ℕ} (S : Set Y) (u : Fin (n + 1) → Y → ℂ)
    (hu : ∀ x ∈ S, u 0 x ≠ 0) (d : ℕ) : ∀ Q : MvPolynomial (Fin (n + 1)) K, Q ≠ 0 → Q.IsHomogeneous d →
      (∀ x ∈ S, eval₂ σ (fun i => u i x) Q = 0) →
      ∃ (Q' : MvPolynomial (Fin (n + 1)) K) (d' : ℕ), (finSuccEquiv K n Q').coeff 0 ≠ 0 ∧ Q'.IsHomogeneous d' ∧
        ∀ x ∈ S, eval₂ σ (fun i => u i x) Q' = 0 := by sorry
