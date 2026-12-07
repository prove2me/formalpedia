-- Prove2me | Theorems.hex_4c.hex_80.Thm_AdiabaticQPE_grover_eq_90
-- name    : AdiabaticQPE.grover_eq_90
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:37.067529+00:00
-- url     : https://prove2.me/theorems/4c80ea34-14aa-5c8e-ba72-d705a0953a04
-- title:
--   Local adiabatic Grover search with a Denjoy–Carleman clock (Appendix A.7, Eqs. (80), (90))
-- statement:
--   Fix $q>1$ and a Denjoy–Carleman clock $F$. There are constants $C,c>0$ and universal constants $k_1,k_2>0$, independent of $N$ and $M$, such that the following holds for every $N$ and every set $S$ of $M\ge1$ marked items among $N$ with $a=M/N\le1/2$:
--
--   1. $\displaystyle\Theta_a(1)=\frac{\arctan\sqrt{(1-a)/a}}{\sqrt{a(1-a)}}$ (80), and $k_1\sqrt{N/M}\le\Theta_a(1)\le k_2\sqrt{N/M}$, so $T=A\Theta_a(1)=\Theta(A\sqrt{N/M})$;
--   2. for every $A\ge1$, running $H_G(s(t))$ from $|u\rangle$ for $0\le t\le T=A\Theta_a(1)$ with the DC-clocked schedule $\Theta_a(s(t))=\Theta_a(1)F(t/T)$ (81), the probability of measuring an unmarked item satisfies
--   $$
--   p_{\mathrm{fail}}\le C\exp\!\Big(-c\,\frac{A}{[\log(e+A)]^q}\Big)\qquad(90).
--   $$
--
--   This is a single-run, high-confidence version of local adiabatic search: the failure probability decays near-exponentially in $A$ while the running time keeps Grover's $\sqrt{N/M}$ scaling.
--
--   **Formalization Note** The evolution is any solution $U$ of $i\,dU/dt=H_G(s(t))U$, $U(0)=I$, on $\mathbb C^N$, and $p_{\mathrm{fail}}=\sum_{i\notin S}|(U(T)u)_i|^2$.
--
--   Differences from the source:
--   - generalization: the fixed Denjoy–Carleman clock $F_q$ → every clock $F$ satisfying `IsDCClock q F` (smooth and monotone on $[0,1]$, $F=0$ near $0$, $F=1$ near $1$, bounds (14)), with the constants chosen after $F$; reason: the paper's constants may depend on the fixed clock (p. 7); Lemma 2 supplies such a clock, so the statement specializes to the paper's
--   - reading: $T=A\Theta_a(1)$ 'up to an immaterial constant rescaling of $A$' and the bound 'after adjusting constants' → $T=A\Theta_a(1)$ exactly, with $C,c$ chosen after $q,F$ and before $N,S,A$; reason: a fixed rescaling of $A$ changes only $C,c$; the paper states the constants are independent of $N$ and $M$
--   - reading: $\Theta_a(1)=\Theta(\sqrt{N/M})$ and $T=\Theta(A\sqrt{N/M})$ → explicit two-sided bounds $k_1\sqrt{N/M}\le\Theta_a(1)\le k_2\sqrt{N/M}$ with universal $k_1,k_2>0$; reason: the formal content of $\Theta(\cdot)$ over $a\in(0,1/2]$
--   - encoding: probability of measuring an unmarked item → $\sum_{i\notin S}|(U(T)u)_i|^2$ for every solution $U$ of the Schrödinger equation on $\mathbb C^N$; reason: Born rule; the solution exists and is unique
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Grover statement (Appendix A.7, Eq. (90)), p. 17

import Mathlib
import Definitions.hex_a3.hex_a8.Def_AdiabaticQPE_Clock
import Definitions.hex_cc.hex_52.Def_AdiabaticQPE_Grover

open Matrix

namespace AdiabaticQPE

/-- **Local adiabatic Grover search with a Denjoy–Carleman clock**, arXiv:2605.22770v1,
Appendix A.7, Eqs. (80) and (90), p. 17. For a Denjoy–Carleman clock `F` there are `C, c > 0`
and universal `k₁, k₂ > 0` such that for every `N`, every marked set `S ⊆ {0,…,N−1}` with
`M = |S| ≥ 1` and `a = M/N ≤ 1/2`:
(80) `Θ_a(1) = arctan √((1 − a)/a) / √(a(1 − a))`, and `k₁ √(N/M) ≤ Θ_a(1) ≤ k₂ √(N/M)`;
(90) for every `A ≥ 1`, running `H_G(s(t))` from `|u⟩` for `T = A Θ_a(1)` under the DC-clocked
schedule (81), the probability of measuring an unmarked item is at most
`C exp(−c A / [log(e + A)]^q)`. -/
theorem grover_eq_90 (q : ℝ) (hq : 1 < q) (F : ℝ → ℝ) (hF : IsDCClock q F) :
    ∃ C c k₁ k₂ : ℝ, 0 < C ∧ 0 < c ∧ 0 < k₁ ∧ 0 < k₂ ∧
      ∀ (N : ℕ) (S : Finset (Fin N)), 1 ≤ S.card → (S.card : ℝ) / N ≤ 1 / 2 →
        groverAction ((S.card : ℝ) / N) 1 =
            Real.arctan (Real.sqrt ((1 - (S.card : ℝ) / N) / ((S.card : ℝ) / N))) /
              Real.sqrt ((S.card : ℝ) / N * (1 - (S.card : ℝ) / N)) ∧
        k₁ * Real.sqrt ((N : ℝ) / S.card) ≤ groverAction ((S.card : ℝ) / N) 1 ∧
        groverAction ((S.card : ℝ) / N) 1 ≤ k₂ * Real.sqrt ((N : ℝ) / S.card) ∧
        ∀ A : ℝ, 1 ≤ A → ∀ U : ℝ → Matrix (Fin N) (Fin N) ℂ,
          IsPropagator (fun t => groverHam S (groverSchedule ((S.card : ℝ) / N) F A t)) U
            (A * groverAction ((S.card : ℝ) / N) 1) →
          unmarkedProb S (U (A * groverAction ((S.card : ℝ) / N) 1) *ᵥ uniformVec N) ≤
            C * Real.exp (-(c * A / Real.log (Real.exp 1 + A) ^ q)) := by sorry

end AdiabaticQPE
