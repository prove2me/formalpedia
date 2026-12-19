-- Prove2me | Theorems.hex_6d.hex_29.Thm_AutobidInapprox_claim_A_1_constants_sharp
-- name    : AutobidInapprox.claim_A_1_constants_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:48:30.822414+00:00
-- url     : https://prove2.me/theorems/6d293ddf-a436-5d37-9f13-31f4a67c5db2
-- title:
--   Claim A.1 constants are optimal: $c>d$ fails for $r^d$, $c>\eta$ fails for $e^{\eta(r-1)}$
-- statement:
--   This theorem shows that the constants $c = d$ and $c = \eta$ in the proof of Claim A.1 cannot be improved.
--
--   Fix a multiplier cap $M$ and a safe multiplier $m_{\mathrm{safe},i}$ with $1 \le m_{\mathrm{safe},i} < M$. Recall that an update function $\psi$ of the value-to-payment ratio satisfies the growth precondition of Lemma 4.8 with constant $c$ if, for every $s>0$,
--   $$
--   \psi(1+s) \;\ge\; \min\{M,\ (1+cs)\, m_{\mathrm{safe},i}\}.
--   $$
--   Consider the polynomial rule (12), $\psi(r) = \min(M, m_{\mathrm{safe},i}\, r^d)$ for $r \ge 1$, and the exponential rule (13), $\psi(r) = \min(M, m_{\mathrm{safe},i}\, e^{\eta(r-1)})$ for $r\ge1$ (both equal $m_{\mathrm{safe},i}$ for $r<1$). Then:
--
--   1. for every degree $d \in \mathbb N$ and every constant $c > d$, the polynomial rule (12) does **not** satisfy the preconditions of Lemma 4.8 with constant $c$;
--   2. for every rate $\eta \ge 0$ and every constant $c > \eta$, the exponential rule (13) does **not** satisfy the preconditions of Lemma 4.8 with constant $c$.
--
--   Together with the explicit form of Claim A.1 (rule (12) works with $c=d$, rule (13) with $c=\eta$), this identifies the best constant of each rule exactly, as long as the cap is not reached at $m_{\mathrm{safe},i}$ (i.e. $m_{\mathrm{safe},i} < M$). The constant $c$ governs how fast a responsive learner raises its multiplier after an RoS surplus in Lemma 4.8.
--
--   **Formalization Note** The precondition is the predicate `IsSafeUpdate M ms c ψ`; the theorem asserts its negation, which already fails on the growth condition for a suitably small $s>0$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, update rules (11)-(13) (p. 22) and proof of Claim A.1 (p. 34)

import Mathlib
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The constants of Claim A.1 are optimal** (arXiv:2602.09110v1, pp. 22, 34). For a safe
multiplier `1 ≤ m_{safe,i} < M`, the polynomial rule (12) of degree `d` violates the growth
precondition of Lemma 4.8 for every constant `c > d`, and the exponential rule (13) with rate
`η ≥ 0` violates it for every `c > η`. -/
theorem claim_A_1_constants_sharp (ms M : ℝ) (h1 : 1 ≤ ms) (h2 : ms < M) :
    (∀ (d : ℕ) (c : ℝ), (d : ℝ) < c → ¬ IsSafeUpdate M ms c (psiPoly ms M d)) ∧
    (∀ η c : ℝ, 0 ≤ η → η < c → ¬ IsSafeUpdate M ms c (psiExp ms M η)) := by sorry

end AutobidInapprox
