-- Prove2me | Theorems.hex_69.hex_40.Thm_Chemotaxis_Paper3_weightedRectangleVectorField_le_strong3
-- name    : Chemotaxis.Paper3.weightedRectangleVectorField_le_strong3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:52.017625+00:00
-- url     : https://prove2.me/theorems/694035c5-5f00-51c2-b5a6-28a1466d2727
-- title:
--   Conditional upper bound for the weighted rectangle vector field
-- statement:
--   Let $N$ be a positive integer parameter that does not enter the inequality. Let $\chi_0$ be the real chemotactic coefficient, $\mu,\nu>0$ the chemical removal and production coefficients, and $a,b\ge0$ the population growth and damping coefficients. Let $m,\alpha,\gamma>0$ and $\beta\ge0$ be the real exponents for the population factor in the chemotactic flux, population damping, chemical production, and chemical sensitivity, respectively. This conditional estimate assumes $m\ge1$, $\gamma\ge1$, and $\alpha+1\ge m+\gamma$ when $\beta=0$, or $\alpha+1\ge m+2\gamma$ when $\beta>0$.
--
--   Let $q$ be a real weight with $\chi_0q>0$. Let $u_*>0$ and $v_*$ be real reference population and chemical levels satisfying $bu_*^\alpha=a$ and $\mu v_*=\nu u_*^\gamma$. Let $L$ and $U$ be real lower and upper population levels with $0<L\le u_*\le U$. Let $C$ be the real coefficient scaling the chemical production difference in the squared term, and let $M_0$ be a real constant satisfying $M_0^2=\mu C^2$. Neither constant is assumed nonnegative. Then
--
--   $$
--   \begin{aligned}
--   &\chi_0q\nu(U^\gamma-L^\gamma)(U^{m-1}+L^{m-1})\\
--   &\quad+\chi_0q\beta U^{m-1}\bigl(C\nu(U^\gamma-L^\gamma)\bigr)^2-b(U^\alpha-L^\alpha)\\
--   &\quad\le-\bigl[a-\chi_0q\nu u_*^{m+\gamma-1}(2+\beta v_*M_0^2)\bigr]
--   \bigl[(U/u_*)^\alpha-(L/u_*)^\alpha\bigr].
--   \end{aligned}
--   $$
--
--   The inequality bounds the sum of the weighted chemotactic terms and the damping term by a coefficient times the difference of the normalized population powers. It does not impose a sign on the coefficient in square brackets.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMRectangleGlobal.lean, lines 142-341, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.Paper2
open Chemotaxis

theorem Chemotaxis.Paper3.weightedRectangleVectorField_le_strong3
    (p : CM2Params) (hm : 1 ≤ p.m) (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + p.γ + (if p.β = 0 then 0 else p.γ))
    {q uStar vStar M0 C U L : ℝ}
    (hχweightpos : 0 < p.χ₀ * q) (huStar : 0 < uStar) (hLpos : 0 < L)
    (hLu : L ≤ uStar) (huU : uStar ≤ U)
    (hbuα : p.b * uStar ^ p.α = p.a)
    (hM0sq : M0 ^ 2 = p.μ * C ^ 2) (hvrel : p.μ * vStar = p.ν * uStar ^ p.γ) :
    p.χ₀ * q * p.ν * (U ^ p.γ - L ^ p.γ) *
          (U ^ (p.m - 1) + L ^ (p.m - 1)) +
        p.χ₀ * q * p.β * U ^ (p.m - 1) *
          (C * (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2 -
        p.b * (U ^ p.α - L ^ p.α) ≤
      -(p.a - (p.χ₀ * q) * p.ν * uStar ^ (p.m + p.γ - 1) *
          (2 + p.β * vStar * M0 ^ 2)) * ((U / uStar) ^ p.α - (L / uStar) ^ p.α) := by sorry
