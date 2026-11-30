-- Prove2me | Theorems.hex_68.hex_09.Thm_ChenWhitt93_JumpDiffusion_downScaled_M1_coordinate
-- name    : ChenWhitt93.JumpDiffusion.downScaled_M1_coordinate
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T11:13:28.283643+00:00
-- url     : https://prove2.me/theorems/68098f4f-a697-5090-a134-f7700112305d
-- title:
--   Pathwise M₁ convergence of scaled downtime at one station
-- statement:
--   Consider a sequence of valid interruptions at a fixed station $j$. Suppose that the up durations divided by $n$ and the down durations divided by $\sqrt n$ converge coordinatewise to $u$ and $d$, with divergent partial sums of $u$ at station $j$. Then
--   $$
--    (t\mapsto n^{-1/2}D^n_j(nt)) \longrightarrow
--    (t\mapsto \widehat D_j(t))
--    \quad\text{in }D((0,\infty),\mathbb R,M_1).
--   $$
--   The limit $\widehat D_j$ is the cumulative sum of limiting down durations at the limiting outage epochs in (4.9). The convergence is the deterministic single-coordinate assertion used in the almost-sure representation of the proof of Lemma 4.1.
-- source:
--   Chen and Whitt, Diffusion approximations for open queueing networks with service interruptions, Queueing Systems 13 (1993), pp. 348–349, Lemma 4.1 and proof following (4.10). https://www.columbia.edu/~ww2040/Chen_Whitt_1993.pdf

import Mathlib
import Definitions.hex_b1.hex_5a.Def_ChenWhitt93_JumpDiffusion_HeavyTraffic

open Filter Topology MeasureTheory
open scoped NNReal

namespace ChenWhitt93.JumpDiffusion

theorem downScaled_M1_coordinate {J : ℕ} (I : ℕ → Interruptions J)
    (u d : Fin J → ℕ → ℝ) (hI : ∀ n, (I n).IsValid)
    (hconv : ∀ j k, Tendsto (fun n => (I n).up j k / (n : ℝ)) atTop (𝓝 (u j k)) ∧
      Tendsto (fun n => (I n).down j k / Real.sqrt n) atTop (𝓝 (d j k)))
    (j : Fin J) (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop) :
    M1Tendsto (fun n t => downScaled (I n) n t j) (fun t => downHat u d t j) := by sorry

end ChenWhitt93.JumpDiffusion
