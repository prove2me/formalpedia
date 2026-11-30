-- Prove2me | Theorems.hex_6e.hex_54.Thm_MinimaxAltRegret_Main_theorem_4_2_optionI
-- name    : MinimaxAltRegret.Main.theorem_4_2_optionI
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:01:08.180286+00:00
-- url     : https://prove2.me/theorems/6e548f31-3fc6-55be-8c96-219859b1f56f
-- title:
--   Theorem 4.2, Option I (exact barycenters)
-- statement:
--   For every dimension $d\ge1$, horizon $T\ge1$, compact convex set $X\subseteq\mathbb R^d$ with nonempty interior, and every sequence of convex losses $f_1,\dots,f_T:X\to[-1,1]$, Option I of Algorithm 2 with $\eta=1/10$ plays the exact barycenters $x_t=\int_X x\,p_t(x)\,dx$, $t=1,\dots,T+1$, of the corrected densities (15). Every such barycenter lies in $X$, and the alternating regret $R_T=\sup_{u\in X}\sum_{t=1}^T\bigl(f_t(x_t)+f_t(x_{t+1})-2f_t(u)\bigr)$ satisfies
--
--   $$R_T\le 4T,\qquad R_T\le 14\,d\log\Bigl(1+\frac Td\Bigr),\qquad R_T\le 4T\delta+10\,d\log\frac1\delta\quad(0<\delta<1).$$
--
--   This is the Option I half of Theorem 4.2; the losses may be chosen adaptively, since Option I is deterministic and the bound holds for every sequence.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed pp. 11-13 (PDF pp. 12-14), Theorem 4.2 (Option I) and its proof, Eq. (20)

import Mathlib
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem theorem_4_2_optionI :
  ∀ (d T : ℕ), 0 < d → 0 < T → ∀ X : Set (Point d), convexBody X →
  ∀ f : ℕ → Point d → ℝ, convexLosses X T f →
      (∀ t ≤ T, continuousAlgorithmI X T f t ∈ X) ∧
      continuousUpperBounds d T (alternatingRegret X T f (continuousAlgorithmI X T f)) := by sorry
end MinimaxAltRegret.Main
