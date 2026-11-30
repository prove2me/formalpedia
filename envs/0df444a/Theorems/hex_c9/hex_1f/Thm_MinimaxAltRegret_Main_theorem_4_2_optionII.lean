-- Prove2me | Theorems.hex_c9.hex_1f.Thm_MinimaxAltRegret_Main_theorem_4_2_optionII
-- name    : MinimaxAltRegret.Main.theorem_4_2_optionII
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:01:21.515812+00:00
-- url     : https://prove2.me/theorems/c91f1731-40bc-4bdb-80b5-e0db22539b03
-- title:
--   Theorem 4.2, Option II (fresh sampling)
-- statement:
--   For every dimension $d\ge1$, horizon $T\ge1$ and compact convex set $X\subseteq\mathbb R^d$ with nonempty interior, consider any probability space carrying adaptively chosen random convex losses $f_1,\dots,f_T:X\to[-1,1]$ and actions $x_1,\dots,x_{T+1}\in X$ produced by Option II of Algorithm 2 with $\eta=1/10$: conditionally on everything revealed before round $t$, including the already committed loss $f_t$, the action $x_t$ is drawn from the corrected density $p_t$ of (15). Then the realized alternating regret $R_T=\sup_{u\in X}\sum_{t=1}^T\bigl(f_t(x_t)+f_t(x_{t+1})-2f_t(u)\bigr)$ is integrable and $B=\mathbb E[R_T]$ satisfies
--
--   $$B\le 4T,\qquad B\le 14\,d\log\Bigl(1+\frac Td\Bigr),\qquad B\le 4T\delta+10\,d\log\frac1\delta\quad(0<\delta<1).$$
--
--   This is the Option II half of Theorem 4.2.
--
--   **Formalization Note** The sampling mechanism is the structure `SampledRun`, whose filtration `before t` contains the past and the committed current loss and whose sampling field gives the conditional law of the action.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed pp. 11-13 (PDF pp. 12-14), Theorem 4.2 (Option II) and its proof, Eq. (20)

import Mathlib
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem theorem_4_2_optionII :
  ∀ (d T : ℕ), 0 < d → 0 < T → ∀ X : Set (Point d), convexBody X →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : ℕ → Ω → Point d → ℝ) (x : ℕ → Ω → X),
      SampledRun μ X T f x →
      Integrable (fun ω => alternatingRegret X T (fun s => f s ω)
        (fun s => (x s ω).val)) μ ∧
      continuousUpperBounds d T (∫ ω, alternatingRegret X T (fun s => f s ω)
        (fun s => (x s ω).val) ∂μ) := by sorry
end MinimaxAltRegret.Main
