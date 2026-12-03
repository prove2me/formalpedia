-- Prove2me | Theorems.hex_b1.hex_bb.Thm_DiestelGraphTheory_four_straight_spoke_sectors
-- name    : DiestelGraphTheory.four_straight_spoke_sectors
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:25:51.940723+00:00
-- url     : https://prove2.me/theorems/b1bbf58f-c684-50f0-91c2-740fe435251a
-- title:
--   Four straight spokes have an alternating pair
-- statement:
--   Four nondegenerate segments with common initial point and pairwise disjoint interiors have a cyclic ordering. In any sufficiently small ball, the first and third spokes divide the ball into two open preconnected sectors, one meeting the second spoke and one meeting the fourth.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), Proposition 5.1.2, first proof, local cyclic order and the Jordan curve separation of alternating Kempe chains. https://diestel-graph-theory.com/basic.html

import Definitions.hex_ca.hex_0e.Def_DiestelGraphTheory_PolygonalArc

namespace DiestelGraphTheory

theorem four_straight_spoke_sectors (o : ℝ × ℝ) (b : Fin 4 → ℝ × ℝ)
    (hne : ∀ i, b i ≠ o)
    (hMeet : ∀ i j, i ≠ j → segment ℝ o (b i) ∩ segment ℝ o (b j) ⊆ {o}) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ r : ℝ, 0 < r → (∀ i, r ≤ dist (b i) o) →
      ∃ U W : Set (ℝ × ℝ), IsOpen U ∧ IsOpen W ∧ IsPreconnected U ∧ IsPreconnected W ∧
        Disjoint U W ∧
        U ∪ W = Metric.ball o r \ (segment ℝ o (b (σ 0)) ∪ segment ℝ o (b (σ 2))) ∧
        (U ∩ segment ℝ o (b (σ 1))).Nonempty ∧
        (W ∩ segment ℝ o (b (σ 3))).Nonempty := by sorry

end DiestelGraphTheory
