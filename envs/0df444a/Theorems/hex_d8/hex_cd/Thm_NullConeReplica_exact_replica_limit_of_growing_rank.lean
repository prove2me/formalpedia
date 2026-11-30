-- Prove2me | Theorems.hex_d8.hex_cd.Thm_NullConeReplica_exact_replica_limit_of_growing_rank
-- name    : NullConeReplica.exact_replica_limit_of_growing_rank
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:17:46.332109+00:00
-- url     : https://prove2.me/theorems/d8cdcd95-df71-4c49-8bd9-0975c80638f1
-- title:
--   Growing finite-cut rank forces divergent mass and vanishing purity
-- statement:
--   Let $P_k$ be finite sets whose cardinalities tend to infinity along a filter. Suppose the weights $w_{k,i}$ for $i\in P_k$ lie in $[m,1]$ for some fixed $m>0$. Then
--
--   $$
--   Z_k=\sum_{i\in P_k}w_{k,i}\longrightarrow\infty,\qquad
--   \frac{\sum_{i\in P_k}w_{k,i}^2}{Z_k^2}\longrightarrow0.
--   $$
--
--   This implication gives the large-rank behavior of exact finite-cut replica mass and purity under a common spectral floor.
-- source:
--   Original Prove2Me replica limit motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eq. (D.47), https://arxiv.org/html/2611.34924v1#A4.E47.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

theorem NullConeReplica.exact_replica_limit_of_growing_rank {κ ι : Type*} {F : Filter κ}
    (P : κ → Finset ι) (w : κ → ι → ℝ) {m : ℝ} (hm : 0 < m)
    (bounds : ∀ k, ∀ i ∈ P k, m ≤ w k i ∧ w k i ≤ 1)
    (grows : Tendsto (fun k => ((P k).card : ℝ)) F atTop) :
    Tendsto (fun k => ∑ i ∈ P k, w k i) F atTop ∧
    Tendsto (fun k => (∑ i ∈ P k, (w k i)^2) / (∑ i ∈ P k, w k i)^2) F (𝓝 0) := by sorry
