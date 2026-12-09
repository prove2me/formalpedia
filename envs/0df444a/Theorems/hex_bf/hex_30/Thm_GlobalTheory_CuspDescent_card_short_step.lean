-- Prove2me | Theorems.hex_bf.hex_30.Thm_GlobalTheory_CuspDescent_card_short_step
-- name    : GlobalTheory.CuspDescent.card_short_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:41:14.104479+00:00
-- url     : https://prove2.me/theorems/bf30e385-b47c-57f2-a354-b9831c555af4
-- title:
--   Cusp Descent: card short step
-- statement:
--   The Cusp Descent construction uses the card short step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L322-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L322-L355

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.CuspDescent.card_short_step (hF : FlowMajSt) (hr : 0 < r) {n : ℕ}
    (hn : ∀ M : ℕ, ∃ cl : X.Λ → Fin n → ZMod M, ∀ v w, cl v = cl w → ∃ u, v - w = (M : ℤ) • u)
    {δ : ℝ} (hδ : 0 < δ) (horth : ∀ x ∈ X.dom, ∀ v w : X.Λ,
      sqLen X x v < δ → sqLen X x w < δ → herm X.Gm (v : Fin r → E) w = 0)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) {ξ : X.Λ} (hξ : X.IsIso (ξ : Fin r → E))
    (hshort : 16 * ((2 * 4 ^ n : ℕ) : ℝ) ^ 2 * sqLen X x ξ < δ) {s : X.Ψ → ℂ} (hy : X.flow ξ s x ∈ X.dom)
    (hm : ∀ τ, X.maj (X.flow ξ s x) τ (Data.emb τ.1 ξ) =
      16 * ((2 * 4 ^ n : ℕ) : ℝ) ^ 2 * X.maj x τ (Data.emb τ.1 ξ)) :
    2 * {v | sqLen X (X.flow ξ s x) v < δ}.ncard ≤ {v | sqLen X x v < δ}.ncard := by sorry
