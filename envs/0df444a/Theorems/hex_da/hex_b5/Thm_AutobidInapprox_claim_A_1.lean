-- Prove2me | Theorems.hex_da.hex_b5.Thm_AutobidInapprox_claim_A_1
-- name    : AutobidInapprox.claim_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:52.727619+00:00
-- url     : https://prove2.me/theorems/dab5fcdd-4335-58b0-8f47-3ffbea702003
-- title:
--   Claim A.1 — the update rules (11)-(13) satisfy Lemma 4.8's preconditions (corrected: m_safe ∈ [1, M])
-- statement:
--   Let $1\le m_s\le M$. The step rule (11), the polynomial rule (12) of degree $d\ge1$ and the exponential rule (13) with rate $\eta>0$, each with safe multiplier $m_s$, satisfy the preconditions of Lemma 4.8: each is nondecreasing on $[0,\infty]$ with values in $[1,M]$, equals $m_s$ below $1$, and for some $c>0$ satisfies $\psi(1+s)\ge\min\{M,(1+cs)m_s\}$ for all $s>0$.
--
--   Differences from the source:
--   - correction: any m_{safe,i} → 1 ≤ m_{safe,i} ≤ M; reason: Lemma 4.8 requires ψ to take values in [1, M] while each rule equals m_{safe,i} below 1; when m_{safe,i} < 1 (for instance when no interval is pacing dominated, or μ is large) none of (11)-(13) meets that precondition. Excluded cases: m_{safe,i} < 1
--   - reading: "d ∈ ℕ is the degree of the polynomial" → d ≥ 1; reason: the proof uses c = d > 0; for d = 0 rule (12) is the constant m_{safe,i}, which satisfies the second bullet for no c > 0 unless m_{safe,i} = M
--   - encoding: ψ defined on (0, ∞) → ψ defined on [0, ∞]; (12) and (13) take their limit M at r = ∞; reason: the ratio r of Lemma 4.8 lies in [0, ∞]
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Claim A.1, p. 34 (PDF 36); (11)-(13), p. 22 (PDF 24)

import Mathlib
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Claim A.1 (Update rules that produce responsive learning sequences)** (arXiv:2602.09110v1,
pp. 22, 34; corrected: `m_{safe,i} ∈ [1, M]`, degree `d ≥ 1`). For a safe multiplier
`m_{safe,i} ∈ [1, M]`, each of the update functions (11), (12) (degree `d ≥ 1`) and (13) (rate
`η > 0`) satisfies the preconditions of Lemma 4.8 for some constant `c > 0`. -/
theorem claim_A_1 (ms M : ℝ) (h1 : 1 ≤ ms) (h2 : ms ≤ M) :
    (∃ c : ℝ, 0 < c ∧ IsSafeUpdate M ms c (psiStep ms M)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 < c ∧ IsSafeUpdate M ms c (psiPoly ms M d)) ∧
    (∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ IsSafeUpdate M ms c (psiExp ms M η)) := by sorry

end AutobidInapprox
