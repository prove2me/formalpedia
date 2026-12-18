-- Prove2me | Theorems.hex_cd.hex_30.Thm_PriorAgnosticAgg_table3_profiles
-- name    : PriorAgnosticAgg.table3_profiles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:19:41.276487+00:00
-- url     : https://prove2.me/theorems/cd303036-3a66-5b2f-a404-2775fdb32009
-- title:
--   Table 3 structures: reports, profile probabilities and omniscient forecasts (proof of Theorem 3.4)
-- statement:
--   The proof of Theorem 3.4 uses the two binary-signal structures of Table 3. In each, both experts receive conditionally independent copies of the same signal $s\in\{s_L,s_H\}$.
--   1. $\pi_A$: $\Theta_A=\{0,\tfrac56\}$ with uniform prior, $\Pr[s_H\mid0]=0$ and $\Pr[s_H\mid\tfrac56]=\tfrac34$.
--   2. $\pi_B$: $\Theta_B=\{\tfrac16,1\}$ with uniform prior, $\Pr[s_H\mid\tfrac16]=\tfrac14$ and $\Pr[s_H\mid1]=1$.
--
--   Then the following quantities match those computed in the paper.
--   1. In both structures each expert reports $x_L=\tfrac16$ after $s_L$ and $x_H=\tfrac56$ after $s_H$.
--   2. The report-profile probabilities are
--   $$\Pr_{\pi_A\circ\pi_A}[x_L,x_L]=\tfrac{17}{32},\quad\Pr_{\pi_A\circ\pi_A}[x_H,x_H]=\tfrac9{32},\quad\Pr_{\pi_A\circ\pi_A}[x_L,x_H]=\tfrac3{32},$$
--   and, symmetrically, $\tfrac9{32},\tfrac{17}{32},\tfrac3{32}$ under $\pi_B\circ\pi_B$.
--   3. The omniscient forecasts are
--   $$f^{\mathrm{Bayes}}_{\pi_A\circ\pi_A}(x)=\begin{cases}\tfrac5{102}&x=(x_L,x_L)\\ \tfrac56&\text{otherwise}\end{cases},\qquad f^{\mathrm{Bayes}}_{\pi_B\circ\pi_B}(x)=\begin{cases}\tfrac{97}{102}&x=(x_H,x_H)\\ \tfrac16&\text{otherwise.}\end{cases}$$
--
--   These are the inputs to the best-response computation that gives the lower bound $\tfrac{31}{1326}$ of Theorem 3.4.
--
--   **Formalization Note** A report or omniscient forecast is the weighted average `wavg` of the two states, with weights given by prior times signal likelihoods (`lik u s` is $u$ if $s=s_H$ and $1-u$ otherwise). By symmetry, the profile $(x_H,x_L)$ has the same probability and forecast as $(x_L,x_H)$.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 3.4 and Table 3, pp. 13-14

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem table3_profiles :
    -- π_A: reports
    wavg ((1 - 1/2) * lik 0 false) (1/2 * lik (3/4) false) 0 (5/6) = 1/6 ∧
    wavg ((1 - 1/2) * lik 0 true) (1/2 * lik (3/4) true) 0 (5/6) = 5/6 ∧
    -- π_A: profile probabilities
    (1 - 1/2) * lik 0 false * lik 0 false + 1/2 * lik (3/4) false * lik (3/4) false = (17/32 : ℝ) ∧
    (1 - 1/2) * lik 0 true * lik 0 true + 1/2 * lik (3/4) true * lik (3/4) true = (9/32 : ℝ) ∧
    (1 - 1/2) * lik 0 false * lik 0 true + 1/2 * lik (3/4) false * lik (3/4) true = (3/32 : ℝ) ∧
    -- π_A: omniscient forecasts
    wavg ((1 - 1/2) * lik 0 false * lik 0 false) (1/2 * lik (3/4) false * lik (3/4) false) 0 (5/6) = 5/102 ∧
    wavg ((1 - 1/2) * lik 0 false * lik 0 true) (1/2 * lik (3/4) false * lik (3/4) true) 0 (5/6) = 5/6 ∧
    wavg ((1 - 1/2) * lik 0 true * lik 0 true) (1/2 * lik (3/4) true * lik (3/4) true) 0 (5/6) = 5/6 ∧
    -- π_B: reports
    wavg ((1 - 1/2) * lik (1/4) false) (1/2 * lik 1 false) (1/6) 1 = 1/6 ∧
    wavg ((1 - 1/2) * lik (1/4) true) (1/2 * lik 1 true) (1/6) 1 = 5/6 ∧
    -- π_B: profile probabilities
    (1 - 1/2) * lik (1/4) false * lik (1/4) false + 1/2 * lik 1 false * lik 1 false = (9/32 : ℝ) ∧
    (1 - 1/2) * lik (1/4) true * lik (1/4) true + 1/2 * lik 1 true * lik 1 true = (17/32 : ℝ) ∧
    (1 - 1/2) * lik (1/4) false * lik (1/4) true + 1/2 * lik 1 false * lik 1 true = (3/32 : ℝ) ∧
    -- π_B: omniscient forecasts
    wavg ((1 - 1/2) * lik (1/4) true * lik (1/4) true) (1/2 * lik 1 true * lik 1 true) (1/6) 1 = 97/102 ∧
    wavg ((1 - 1/2) * lik (1/4) false * lik (1/4) true) (1/2 * lik 1 false * lik 1 true) (1/6) 1 = 1/6 ∧
    wavg ((1 - 1/2) * lik (1/4) false * lik (1/4) false) (1/2 * lik 1 false * lik 1 false) (1/6) 1 = 1/6 := by sorry
end PriorAgnosticAgg
