-- Prove2me | Theorems.hex_69.hex_b5.Thm_GlobalTheory_FlagHook_abs_eval_iterate_pderiv_prod_le
-- name    : GlobalTheory.FlagHook.abs_eval_iterate_pderiv_prod_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:20.432167+00:00
-- url     : https://prove2.me/theorems/69b52c43-b8b3-40b0-abe4-32fedcba5d5d
-- title:
--   Flag Hook: abs eval iterate pderiv prod le
-- statement:
--   The Flag Hook construction uses the abs eval iterate pderiv prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDerivativeRatioBound.lean#L33-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDerivativeRatioBound.lean#L33-L59

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook

theorem GlobalTheory.FlagHook.abs_eval_iterate_pderiv_prod_le {σ κ : Type} [DecidableEq κ] (i : σ) (v : σ → ℝ)
    (f : κ → MvPolynomial σ ℝ) (e w : κ → ℝ) (T : ℝ) (he : ∀ k, pderiv i (f k) = C (e k))
    (n : ℕ) (S : Finset κ) (hw : ∀ k ∈ S, 0 ≤ w k) (hew : ∀ k ∈ S, |e k| ≤ w k * |eval v (f k)|)
    (hT : ∑ k ∈ S, w k ≤ T) :
    |eval v ((pderiv i)^[n] (∏ k ∈ S, f k))| ≤ T ^ n * |eval v (∏ k ∈ S, f k)| := by sorry
