-- Prove2me | Theorems.hex_93.hex_7e.Thm_MinimaxAltRegret_Main_continuous_density_regret_bound
-- name    : MinimaxAltRegret.Main.continuous_density_regret_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:01:09.249488+00:00
-- url     : https://prove2.me/theorems/937ef63a-eb2a-59db-a129-ff4e50ff8d84
-- title:
--   Pathwise density form of inequality (20)
-- statement:
--   Let $X\subseteq\mathbb R^d$ ($d\ge1$) be a compact convex set with nonempty interior and let $f_1,\dots,f_T:X\to[-1,1]$ ($T\ge1$) be convex. With the endpoint convention $f_0=f_{T+1}=0$, effective losses $h_t=f_{t-1}+f_t$, and the corrected densities $p_t$ of Algorithm 2 with $\eta=1/10$ (Eq. (15)), for every comparator $u\in X$ and every $\delta\in(0,1)$,
--
--   $$\sum_{t=1}^{T+1}\int_X p_t(x)\,h_t(x)\,dx\;-\;2\sum_{t=1}^{T}f_t(u)\;\le\;4T\delta+10\,d\log\frac1\delta .$$
--
--   This is the pathwise inequality behind (20) in the proof of Theorem 4.2: summing the one-step potential inequality of Lemma 4.4 telescopes to $-F(R_{T+1})$, and Lemma 4.5 compares $F(R_{T+1})$ with $R_{T+1}(u)=-2\sum_t f_t(u)$. Both options of Algorithm 2 derive their regret bounds from it (Option I through Jensen's inequality, Option II through the sampling rule).
--
--   **Formalization Note** Rounds are zero-based: index $t\in\{0,\dots,T\}$ carries the density $p_{t+1}$ and the effective loss `continuousPrevious T f t + continuousPadded T f t`, and the losses are $f\,0,\dots,f\,(T-1)$.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed pp. 12-13 (PDF pp. 13-14), Lemmas 4.4 and 4.5 and the proof of Theorem 4.2 up to Eq. (20)

import Mathlib
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem continuous_density_regret_bound (d T : ℕ) (hd : 0 < d) (hT : 0 < T)
    (X : Set (Point d)) (hX : convexBody X) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) (u : Point d) (hu : u ∈ X)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (∑ t ∈ Finset.range (T+1), ∫ x, continuousDensity X T f t x *
        (continuousPrevious T f t x + continuousPadded T f t x) ∂bodyMeasure X) -
      2 * ∑ t ∈ Finset.range T, f t u ≤
      4*(T : ℝ)*δ + 10*(d : ℝ)*Real.log (1/δ) := by sorry
end MinimaxAltRegret.Main
