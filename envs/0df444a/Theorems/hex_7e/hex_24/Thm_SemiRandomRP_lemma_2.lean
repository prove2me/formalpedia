-- Prove2me | Theorems.hex_7e.hex_24.Thm_SemiRandomRP_lemma_2
-- name    : SemiRandomRP.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:45.670994+00:00
-- url     : https://prove2.me/theorems/7e243267-aad0-57c5-9b02-f3542a9f7b61
-- title:
--   Lemma 2 — an extreme strategy maximizes the expectation (stated for every function of the source output)
-- statement:
--   Let $0<\delta\le1/2$, $A\subseteq\{0,1\}^n$ and $A'=A\cap g_s(A)$, where $s$ is an $n$-bit $\delta$ semi-random string. Then there is an extreme strategy (all biases $\delta$ or $1-\delta$) which maximizes $E(|A'|)$ over all $\delta$ semi-random strategies.
--
--   The Lean statement proves this for every real function $F$ of $s$: there is an extreme strategy $T^*$ with $E_T[F(s)]\le E_{T^*}[F(s)]$ for every $\delta$-strategy $T$.
--
--   Differences from the source:
--   - generalization: E(|A ∩ g_s(A)|) → E(F(s)) for every F : {0,1}^n → ℝ; reason: the printed proof (convex combination of extreme strategies) uses nothing about |A′|; F(s) = |A ∩ g_s(A)| gives the printed lemma, and the proof of the two-set bound applies it to μ_s(A,B)
--   - encoding: an extreme strategy which maximizes E(|A′|) → ∃ T* with values in {δ, 1 − δ} on every finite string and E_T ≤ E_{T*} for every δ-strategy T; reason: an extreme strategy is a δ-strategy since δ ≤ 1/2; 'maximizes' means its value is at least every strategy's
--   - encoding: a δ semi-random source / distribution → a δ-strategy T : List Bool → ℝ with δ ≤ T u ≤ 1 − δ, and law T m the law of the first m output bits; reason: the first m bits of every δ semi-random distribution have exactly this law for T the printed conditional probabilities, and every δ-strategy gives one (Section 2, PDF 6); no instance changes
-- source:
--   Cornell TR 88-959, Lemma 2, p. 8 (PDF 10)

import Mathlib
import Definitions.hex_f8.hex_d2.Def_SemiRandomRP_Source

namespace SemiRandomRP

/-- Cornell TR 88-959, Lemma 2, p. 8 (PDF 10), for every real-valued function of the `n`-bit
source output (the paper's case is `F(s) = |A ∩ g_s(A)|`): for `0 < δ ≤ 1/2` there is an
extreme strategy `T*` (all biases `δ` or `1 - δ`) whose expectation of `F` is at least that of
every δ-strategy, i.e. an extreme strategy maximizes `E(F)`. -/
theorem lemma_2 (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (n : ℕ) (F : (Fin n → Bool) → ℝ) :
    ∃ Tstar : List Bool → ℝ, IsExtremeStrategy δ Tstar ∧
      ∀ T : List Bool → ℝ, IsDeltaStrategy δ T → expect T n F ≤ expect Tstar n F := by sorry
