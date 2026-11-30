-- Prove2me | Theorems.hex_7f.hex_d1.Thm_OnlineRealSampling_Exact_Aux_sample_counts_total
-- name    : OnlineRealSampling.Exact.Aux.sample_counts_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:59.033809+00:00
-- url     : https://prove2.me/theorems/7fd17da4-41ed-533c-8951-36d602e8f00c
-- title:
--   Expected space, oracle calls and operations of Sample
-- statement:
--   There is an absolute constant $K$ such that for every word size $w\ge1$, every CDF $F$ with a valid oracle and all $1\le M\le\Delta$, with $Z$ uniform on $\{0,\dots,M-1\}$ independent of the fair bits, the call $\mathrm{Sample}(F,(Z,M),\Delta)$ satisfies
--
--   $$\mathbb E[S]\le K\big(\log\Delta+\mathbb E_{X\sim F}[\log X]\big),\qquad \mathbb E[\#\text{calls}]\le K\,\mathbb E_{X\sim F}[\log X],\qquad \mathbb E[\#\text{ops}]\le K\,\mathbb E_{X\sim F}[\log X],$$
--
--   where $S$ is the peak temporary space and $\log x=\ln\max\{x,e\}$. These follow from Propositions 5.7 and 5.11 together with Corollary C.2.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Propositions 5.7, 5.11, Corollary C.2 and proof of Theorem 1.2 (68)–(69), pp. 11–15

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- Unconditional expected temporary space, oracle calls and arithmetic operations of one call
`Sample(F, (Z, M), Δ)` with `Z ∼ Unif{0,…,M-1}`. -/
theorem sample_counts_total :
    ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ O : CDFOracle, O.Valid → ∀ M Δ : ℕ, 1 ≤ M → M ≤ Δ →
      ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.space p ∂(stepMeasure M) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (slog Δ) +
            ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * slog x)) ∧
        ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.calls p ∂(stepMeasure M) ≤
          ENNReal.ofReal K * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * slog x) ∧
        ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.ops p ∂(stepMeasure M) ≤
          ENNReal.ofReal K * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * slog x) := by sorry
end OnlineRealSampling.Exact.Aux
