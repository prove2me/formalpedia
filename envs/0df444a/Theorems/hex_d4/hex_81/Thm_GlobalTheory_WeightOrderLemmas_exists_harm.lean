-- Prove2me | Theorems.hex_d4.hex_81.Thm_GlobalTheory_WeightOrderLemmas_exists_harm
-- name    : GlobalTheory.WeightOrderLemmas.exists_harm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:02:31.33527+00:00
-- url     : https://prove2.me/theorems/d481da39-d228-5184-bdae-133d16d7e21f
-- title:
--   Weight Order Lemmas: exists harm
-- statement:
--   The Weight Order Lemmas construction uses the exists harm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L378-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L378-L422

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ ι κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] (x y : ι → κ → σ)
variable {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.exists_harm (φ : K →+* ℂ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (w : σ → ρ) (wx wy : ι → ρ)
    (hx : ∀ i b, w (x i b) = wx i) (hy : ∀ i b, w (y i b) = wy i) {a : ρ → ℕ} {P : MvPolynomial σ K}
    (hP : Deg w a P) : ∃ h, Deg w a h ∧ (∀ i, lp x y i h = 0) ∧ P - h ∈ Ideal.span (Set.range (qf x y K)) := by sorry
