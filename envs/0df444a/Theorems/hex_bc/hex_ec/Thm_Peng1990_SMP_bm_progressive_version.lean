-- Prove2me | Theorems.hex_bc.hex_ec.Thm_Peng1990_SMP_bm_progressive_version
-- name    : Peng1990.SMP.bm_progressive_version
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:24:32.379472+00:00
-- url     : https://prove2.me/theorems/bcec7268-a759-49c7-8519-b9a7ca4f632c
-- title:
--   A $d$-dimensional Brownian motion has a progressive modification
-- statement:
--   Let $B$ be a standard $d$-dimensional Wiener process with natural (uncompleted) filtration $(\mathcal F^t)$. Then there is a process $B'$ which is progressively measurable with respect to $(\mathcal F^t)$ and is a modification of $B$: for every $t\ge0$, $B'(t)=B(t)$ almost surely.
--
--   Only almost every path of $B$ is continuous, so $B$ itself need not be jointly measurable; the modification $B'(t)=\lim_m B(\lfloor 2^m t\rfloor/2^m)$ (where the limit exists) is. This is used to build progressive versions of stochastic integrals.
-- source:
--   Peng 1990 (SIAM J. Control Optim. 28(4), https://doi.org/10.1137/0328054), p. 967, setting: standard d-dimensional Wiener process with natural filtration; standard fact (Karatzas-Shreve, Brownian Motion and Stochastic Calculus, Thm 2.9.1 / Markov property)

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

theorem Peng1990.SMP.bm_progressive_version {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : Peng1990.SMP.IsStdBrownian P B) :
    ∃ B' : ℝ≥0 → Ω → Fin d → ℝ, IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) B' ∧
      ∀ t, B' t =ᵐ[P] B t := by sorry
