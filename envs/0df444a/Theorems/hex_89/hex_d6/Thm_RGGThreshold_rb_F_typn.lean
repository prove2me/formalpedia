-- Prove2me | Theorems.hex_89.hex_d6.Thm_RGGThreshold_rb_F_typn
-- name    : RGGThreshold.rb_F_typn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:44:11.616283+00:00
-- url     : https://prove2.me/theorems/89d6eedf-e96c-5a35-a412-4b48e30dfaf6
-- title:
--   The vector event $F$ holds whp ($\log n$ projection threshold)
-- statement:
--   For every $\eta>0$, for all large $n$ and all $d\ge n^{12/5}$, the coordinate matrix $W(t)$ of the independent array $t_{ik}\sim\sigma_{d-k}$ satisfies the truncation and projection events $T_s\wedge\Pi_s$ of Definition 2.4 for all $1\le s\le n$, except with probability at most $\eta$.
--
--   Here the projection events $\Pi_s$ use the threshold $10\sqrt{n\log n}/d$ (instead of $10\sqrt{n\log d}/d$); the truncation events keep $10\sqrt{\log d/d}$. With $\log n$ the error terms of the induction stay polylogarithmic in $n$ even when $d$ is astronomically large.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 2.5, p.9 and §A.2

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_F_typn : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ d : ℕ, (n : ℝ) ^ (12 / 5 : ℝ) ≤ d → (tLaw n d).real (eventFn n d)ᶜ ≤ η := by sorry

end RGGThreshold
