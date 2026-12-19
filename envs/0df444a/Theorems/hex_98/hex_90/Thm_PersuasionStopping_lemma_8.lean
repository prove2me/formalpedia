-- Prove2me | Theorems.hex_98.hex_90.Thm_PersuasionStopping_lemma_8
-- name    : PersuasionStopping.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:21.638548+00:00
-- url     : https://prove2.me/theorems/9890bfc4-9e11-5760-936d-866755a104c8
-- title:
--   Lemma 8 — existence and boundary behaviour of the threshold ODE (8) (corrected: 1.1 reaches m0; clause 2 needs m0 ≤ 1)
-- statement:
--   Let the prior density $\mu$ be continuous and positive on $[0,1]$ (extended by constants outside), $r>0$, $\epsilon>0$, and let $(a,b)$ on $[0,T_0)$ be a maximal solution in $E=(-\epsilon,0.5)\times(0.5,1+\epsilon)$ of (8) with $a(0)=0$, $b(0)=1$; let $m^*=b(T_0-)$. Then:
--   1. For every $m_0\ge0.5$: 1) if $m_0\ge m^*$, there is $T\in(0,T_0]$ with $\lim_{t\uparrow T}b(t)=m^*$ and $\lim_{t\uparrow T}a(t)\le0.5$ (as printed); and if moreover $m_0\le1$, then $b(T)=m_0$ (with $a(T)\le0.5$) for some $T\in[0,T_0)$, or $m_0=m^*$; 2) if $m_0<m^*$, there is $T\in(0,T_0]$ with $\lim_{t\uparrow T}a(t)=0.5$ and $\lim_{t\uparrow T}b(t)>m_0$.
--   2. For $0.5<m_0\le1$: if $E[(m_0-\theta)\mathbf 1\{\theta<0.5\}]>1-m_0$, then $b(T)=m_0$ for some $T\in[0,T_0)$.
--
--   Differences from the source:
--   - correction: 1.1) "lim_{t↑T} b(T) = m*" → both the printed clause and the intended one: b(T) = m0 for some T ∈ [0, T0) or m0 = m* = b(T0−), for m* ≤ m0 ≤ 1; reason: the printed limit is of a constant and holds trivially at T = T0; the proof (p. 46: "there exists T ≥ 0 such that b(T−) = m0 by the Intermediate Value Theorem") and Theorem 6's use (β(0) = m0) give the intended clause; m0 ≤ 1 is needed because b ≤ b(0) = 1
--   - correction: 2. "Fix m0 > 0.5" → 0.5 < m0 ≤ 1; reason: false as printed for m0 > 1: e.g. m0 = 2 gives E[(2 − θ)1{θ < 0.5}] ≥ 0 > −1 = 1 − m0, but b ≤ 1 < m0 (DISPROOF.md)
--   - correction: prior "PDF µ" (no regularity) → µ continuous and positive on [0,1] (IsRegularDensity); reason: the proof applies Peano with "µ is still continuous and bounded away from 0" (p. 45); excluded cases: densities that vanish or are discontinuous on [0,1], where (8) divides by 0 or Peano does not apply
--   - reading: T0 = sup{t0 : a solution of (8) is defined on [0,t0] and b(t0) ≥ 0.5}, m* = b(T0−) → (a, b) any maximal solution in E on [0, T0) (so b > 0.5 there) and m* its left limit at T0, given as a hypothesis; reason: the proof: "Let the maximal solution … be defined on an interval I", "T0 = sup I and m* = lim b"; Peano gives no uniqueness, so the lemma is stated for every maximal solution
--   - encoding: µ, M outside [0,1] → µ(m) = µ(0) for m < 0, µ(1) for m > 1; M(x) = ∫_0^x µ; reason: the extension in the proof (p. 45)
--   - encoding: ∃ T ≥ 0 with left limits at T → T ∈ (0, T0]; reason: a left limit at T = 0 is over an empty time set
--   - encoding: E[·] → the integral against the prior with density µ; reason: E is under the prior
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Lemma 8, p. 45

import Mathlib
import Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Lemma 8** (arXiv:2406.12278v4, Lemma 8, p. 45; clause 1.1 with its typo repaired and clause 2
with the boundary `m0 ≤ 1`). Let `(a, b)` on `[0, T0)` be a maximal solution, in
`E = (−ε, 0.5) × (0.5, 1 + ε)`, of the system (8) `a' = x(a, b)`, `b' = y(a, b)` with `b(0) = 1`,
`a(0) = 0`, and let `m* = b(T0−)`. Then
1. for every `m0 ≥ 0.5`: 1) if `m0 ≥ m*`, there exists `T` with `lim_{t↑T} b(t) = m*` and
   `lim_{t↑T} a(t) ≤ 0.5` (as printed), and, if moreover `m0 ≤ 1`, `b` reaches `m0`: `b(T) = m0` for
   some `T ∈ [0, T0)`, or `m0 = m* = b(T0−)` (the intended reading); 2) if `m0 < m*`, there exists
   `T` with `lim_{t↑T} a(t) = 0.5` and `lim_{t↑T} b(t) > m0`;
2. for `0.5 < m0 ≤ 1`, `E[(m0 − m) 1{m < 0.5}] > 1 − m0` implies `b(T) = m0` for some `T`. -/
theorem lemma_8 (r ε : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hdens : CentralBank.IsRegularDensity dens) (a b : ℝ → ℝ) (T0 : ℝ)
    (hsol : CentralBank.IsMaxSol8 dens r ε a b T0) (mstar : ℝ)
    (hm : Tendsto b (𝓝[<] T0) (𝓝 mstar)) :
    (∀ m0 : ℝ, 0.5 ≤ m0 → mstar ≤ m0 →
      ∃ T ∈ Ioc 0 T0, Tendsto b (𝓝[<] T) (𝓝 mstar) ∧
        ∃ L : ℝ, L ≤ 0.5 ∧ Tendsto a (𝓝[<] T) (𝓝 L)) ∧
    (∀ m0 : ℝ, 0.5 ≤ m0 → mstar ≤ m0 → m0 ≤ 1 →
      (∃ T ∈ Ico 0 T0, b T = m0 ∧ a T ≤ 0.5) ∨ m0 = mstar) ∧
    (∀ m0 : ℝ, 0.5 ≤ m0 → m0 < mstar →
      ∃ T ∈ Ioc 0 T0, Tendsto a (𝓝[<] T) (𝓝 0.5) ∧
        ∃ L : ℝ, m0 < L ∧ Tendsto b (𝓝[<] T) (𝓝 L)) ∧
    ∀ m0 : ℝ, 0.5 < m0 → m0 ≤ 1 →
      1 - m0 < ∫ θ in Iio (0.5 : ℝ), (m0 - θ) ∂(CentralBank.priorOf dens) →
        ∃ T ∈ Ico 0 T0, b T = m0 := by sorry

end PersuasionStopping
