-- Prove2me | Theorems.hex_70.hex_76.Thm_PriceCapacities_UpperBound_Support_transfer_lemma
-- name    : PriceCapacities.UpperBound.Support.transfer_lemma
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-28T00:19:54.90193+00:00
-- url     : https://prove2.me/theorems/70765453-2036-47fb-b40e-b9685b77edeb
-- title:
--   Lemma 5.8 — transfer from dual error to capacitated assignment cost
-- statement:
--   Let $P,Q$ be nonnegative weighted point sets of equal mass, $D$ a nonnegative assignment cost matrix, and $h$ a feasible load vector. Let $0<U$ be at most the unconstrained cost of $P$. Suppose that at every price $\beta$ the absolute difference of the two dual sums is at most $\varepsilon\sqrt{U(U+P(L_\beta)+Q(L_\beta))}$, where $L_\beta$ is the least assignment cost among price-minimizing centers. For $0<\varepsilon<1/8$, $$|\operatorname{cost}(Q,D,h)-\operatorname{cost}(P,D,h)|\leq8\varepsilon\operatorname{cost}(P,D,h).$$ This converts uniform control of dual objectives to relative error in each prescribed-load cost.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Transfer.lean#L208

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
open CapCoreset

namespace PriceCapacities.UpperBound.Support

theorem transfer_lemma {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι] {P Q : WSet X} (hP : IsNonneg P) (hQ : IsNonneg Q)
    (hmass : mass Q = mass P) {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i)
    {h : ι → ℝ} (hh : IsLoad P h) {OPT ε : ℝ} (hOPT : 0 < OPT)
    (hOPTle : OPT ≤ uncCost P D) (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (h12 : ∀ β, |wsum Q (dualF D β) - wsum P (dualF D β)| ≤
      ε * Real.sqrt (OPT * (OPT + wsum P (assignL D β) + wsum Q (assignL D β)))) :
    |capCost Q D h - capCost P D h| ≤ 8 * ε * capCost P D h := by sorry

end PriceCapacities.UpperBound.Support
