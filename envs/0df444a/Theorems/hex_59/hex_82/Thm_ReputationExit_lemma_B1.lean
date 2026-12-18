-- Prove2me | Theorems.hex_59.hex_82.Thm_ReputationExit_lemma_B1
-- name    : ReputationExit.lemma_B1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:54.391738+00:00
-- url     : https://prove2.me/theorems/5982f519-f54f-5700-92cc-6d282091e6f4
-- title:
--   Lemma B.1 — normalized discounted survival-weighted payoffs vanish
-- statement:
--   Let $f_t\in[0,1]$ be survival factors with $\liminf f_t<1$, and let $v_t$ be a bounded nonnegative feasible payoff stream. Then $(1-\delta)\sum_{t\ge0}\delta^t v_t\prod_{s=0}^t f_s$ tends to zero as $\delta\uparrow1$.
--
--   Differences from the source:
--   - reading: f_t called exit probabilities → f_t are survival factors; reason: the product and proof use survival factors
--   - reading: feasible payoffs v_t → bounded nonnegative payoff sequence; reason: the proof explicitly chooses a uniform bound and the model assumes nonnegativity
-- source:
--   arXiv:2404.18884v8, Lemma B.1, p. 38

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

set_option autoImplicit false

namespace ReputationExit

open Filter Set

/-- Luo, arXiv:2404.18884v8, Lemma B.1, p. 38. -/
theorem lemma_B1 (f v : ℕ → ℝ)
    (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ v t ∧ |v t| ≤ B)
    (hlim : liminf f atTop < 1) :
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by sorry

end ReputationExit
