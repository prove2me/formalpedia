-- Prove2me | Theorems.hex_70.hex_75.Thm_ThinningSprinkling306_ToughCycles_Aux_sampleProbability_eq_sum
-- name    : ThinningSprinkling306.ToughCycles.Aux.sampleProbability_eq_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:47:06.867837+00:00
-- url     : https://prove2.me/theorems/70750773-5c2c-4cc0-ada7-09c369357393
-- title:
--   Bernoulli subset law as a finite sum
-- statement:
--   Let $n\in\mathbb N$, $p\in\mathbb R$, and write $\bar p=\max(0,\min(1,p))$ for the clamped parameter. For a $\bar p$-random subset $V_{\bar p}$ of $\{0,\dots,n-1\}$ (each element retained independently with probability $\bar p$) and any property $E$ of finite sets,
--
--   $$\Pr\big(E(V_{\bar p})\big)=\sum_{S:\,E(S)}\bar p^{\,|S|}(1-\bar p)^{\,n-|S|}.$$
--
--   This identifies the measure-theoretic Bernoulli subset law with the elementary finite-sum formula, so that probability estimates can be carried out by finite summation.
--
--   **Formalization Note** The left side is `sampleProbability p E`, defined through Mathlib's `setBernoulli` measure.
-- source:
--   Christoph, Hunter, Sudakov, Thinning and Sprinkling (STOC 2027 #306), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/306.pdf, Section 2 (p-random sets), printed p. 4

import Definitions.hex_7b.hex_40.Def_ThinningSprinkling306_ToughCycles_Sampling

namespace ThinningSprinkling306.ToughCycles.Aux

open Classical in
/-- The Bernoulli subset law as an explicit finite sum of product weights. -/
theorem sampleProbability_eq_sum {n : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) :
    sampleProbability p E =
      ∑ S ∈ Finset.univ.filter E, (probabilityParameter p : ℝ) ^ S.card *
        (1 - (probabilityParameter p : ℝ)) ^ (n - S.card) := by sorry

end ThinningSprinkling306.ToughCycles.Aux
