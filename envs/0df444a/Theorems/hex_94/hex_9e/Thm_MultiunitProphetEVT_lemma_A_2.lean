-- Prove2me | Theorems.hex_94.hex_9e.Thm_MultiunitProphetEVT_lemma_A_2
-- name    : MultiunitProphetEVT.lemma_A_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:57.220072+00:00
-- url     : https://prove2.me/theorems/949e7265-9084-5e70-8c42-716d14583650
-- title:
--   Lemma A.2 — $s_k=(1-\gamma)v_k^{1/(1-\gamma)}=k-\frac\gamma2\log k+O(1)$
-- statement:
--   Fix $\gamma\in(0,1)$, let $\{v_k\}$ be the sequence of Theorem 3.1 (its existence is part of the claim) and $s_k=(1-\gamma)v_k^{1/(1-\gamma)}$. Then as $k\to\infty$
--   $$s_k=k-\frac\gamma2\log k+O(1),\qquad\text{and hence}\qquad \frac{s_k}k=1-\frac\gamma2\,\frac{\log k}k+O\Big(\frac1k\Big).$$
--
--   Differences from the source:
--   - encoding: {v_k} obtained recursively as in Theorem 3.1 → ∃ v, IsVSeq γ v ∧ …; reason: IsVSeq determines v_k for every k ≥ 1 (v_1 = 1, v_k − v_{k−1} the unique positive root), so ∃ is the same as 'the sequence'; existence and uniqueness of the roots become part of the claim, as in the source
--   - encoding: O(1), O(1/k) as k → ∞ → =O[atTop] over k : ℕ; reason: Lean convention
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Lemma A.2, p. A2 (PDF 21)

import Mathlib
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq

namespace MultiunitProphetEVT

open Filter Set Asymptotics

/-- **Lemma A.2** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Lemma A.2, p. A2 (PDF 21)). Fix `γ ∈ (0, 1)` and let `{v_k}` be
the sequence of Theorem 3.1; `s_k := (1 − γ) v_k^{1/(1−γ)}`. Then as `k → ∞`,
`s_k = k − (γ/2) log k + O(1)`, and hence `s_k/k = 1 − (γ/2)(log k)/k + O(1/k)`.

**Formalization Note.** `O(·)` is Mathlib's `=O[atTop]` over `k : ℕ`; `log` is the natural
logarithm. The existence of `{v_k}` (`IsVSeq`) is part of the claim. Both displayed conclusions
are stated. -/
theorem lemma_A_2 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ v : ℕ → ℝ, IsVSeq γ v ∧
      (fun k : ℕ => (1 - γ) * v k ^ (1 / (1 - γ)) - ((k : ℝ) - γ / 2 * Real.log k))
        =O[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
      (fun k : ℕ => (1 - γ) * v k ^ (1 / (1 - γ)) / k - (1 - γ / 2 * (Real.log k / k)))
        =O[atTop] (fun k : ℕ => 1 / (k : ℝ)) := by sorry

end MultiunitProphetEVT
