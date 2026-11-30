-- Prove2me | Theorems.hex_a9.hex_4a.Thm_RamanujanLiftTower136_Tower_prop_5_1_elementary_steps
-- name    : RamanujanLiftTower136.Tower.prop_5_1_elementary_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:37:52.638242+00:00
-- url     : https://prove2.me/theorems/a94a423d-dd1a-54cf-a0bd-1dcf0545a4f7
-- title:
--   $|\lambda|\le2\sqrt p$ from Satake parameters, $p+1>2\sqrt p$, and the spectral gap (5.1)
-- statement:
--   This collects the elementary steps that follow the automorphic input in the proof of Proposition 5.1 and in equation (5.1).
--
--   1. **Ramanujan bound from Satake parameters.** Let $p\in\mathbb N$ and $\beta,\gamma,\lambda\in\mathbb C$ with $\beta+\gamma=\lambda$ and $|\beta|=|\gamma|=\sqrt p$. Then
--   $$|\lambda|\le 2\sqrt p .$$
--   This is how Blasius's theorem ($\beta+\gamma=\lambda_P$, $\beta\gamma=p$, $|\beta|=|\gamma|=\sqrt p$) yields the eigenvalue bound $|\lambda_P|\le2\sqrt p$.
--
--   2. **The trivial eigenvalue is isolated.** For every prime $p$,
--   $$2\sqrt p<p+1 .$$
--   Hence the degree $d=p+1$ has multiplicity one, which proves that the graph is connected.
--
--   3. **Spectral gap (5.1).** For every prime $p$, with $d=p+1$,
--   $$\frac{2\sqrt p}{p+1}=\frac{2\sqrt{d-1}}{d}\qquad\text{and}\qquad 1-\frac{2\sqrt{d-1}}{d}>0 .$$
--   So the random-walk operator has a positive absolute spectral gap of at least $1-2\sqrt{d-1}/d$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 5, proof of Proposition 5.1 ('β+γ=λP, βγ=p, |β|=|γ|=√p. Hence |λP| ≤ 2√p'), the paragraph after it ('Since p+1 > 2√p ...'), and equation (5.1)

import Mathlib

theorem RamanujanLiftTower136.Tower.prop_5_1_elementary_steps :
    (∀ (p : ℕ) (β γ lam : ℂ), β + γ = lam → ‖β‖ = Real.sqrt p → ‖γ‖ = Real.sqrt p →
      ‖lam‖ ≤ 2 * Real.sqrt p) ∧
    (∀ p : ℕ, p.Prime → 2 * Real.sqrt p < (p : ℝ) + 1) ∧
    (∀ p : ℕ, p.Prime →
      2 * Real.sqrt p / ((p : ℝ) + 1) = 2 * Real.sqrt (((p + 1 : ℕ) : ℝ) - 1) / ((p + 1 : ℕ) : ℝ) ∧
      0 < 1 - 2 * Real.sqrt (((p + 1 : ℕ) : ℝ) - 1) / ((p + 1 : ℕ) : ℝ)) := by sorry
