-- Prove2me | Theorems.hex_ba.hex_5c.Thm_CirclePackingConstants_thirty_six_extremal_contact_components_span_square
-- name    : CirclePackingConstants.thirty_six_extremal_contact_components_span_square
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T05:34:33.817201+00:00
-- url     : https://prove2.me/theorems/ba5c67a9-d348-5d45-a070-91c350d0958a
-- title:
--   Four-sided contact components at a hypothetical 36-point counterexample
-- statement:
--   If a configuration of 36 points in the unit square has every pair farther apart than $1/5$, then a maximizing configuration $q$ exists with minimum distance $s$ satisfying $1/5<s<1/4$. Join two distinct points of $q$ when their distance is exactly $s$. The configuration can be chosen so that every connected component containing an edge meets all four sides of the square. At least one such component exists. Thus any violation of the proposed exact 36-circle constant has an extremal witness with a four-sided connected contact graph after isolated vertices and other components are disregarded.
-- source:
--   Finite contact minimization, axis stretching, and a collinear-chain integrality argument.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem thirty_six_extremal_contact_components_span_square (p : Fin 36 → CirclePackingConstants.Point)
    (box : ∀ i, 0≤ (p i).1 ∧ (p i).1≤1 ∧ 0≤ (p i).2 ∧ (p i).2≤1)
    (far : ∀ i j, i≠j → 1/25 < CirclePackingConstants.sqDist (p i) (p j)) :
    ∃ s : ℝ, ∃ q : Fin 36 → CirclePackingConstants.Point,
      1/5< s ∧ s<1/4 ∧
      (∀ i, 0≤ (q i).1 ∧ (q i).1≤1 ∧ 0≤ (q i).2 ∧ (q i).2≤1) ∧
      (∀ i j, i≠j → s^2≤ CirclePackingConstants.sqDist (q i) (q j)) ∧
      (∀ r : Fin 36 → CirclePackingConstants.Point,
        (∀ i, 0≤ (r i).1 ∧ (r i).1≤1 ∧ 0≤ (r i).2 ∧ (r i).2≤1) →
        ∃ i j, i≠j ∧ CirclePackingConstants.sqDist (r i) (r j)≤ s^2) ∧
      let E := fun i j : Fin 36 => i≠j ∧ CirclePackingConstants.sqDist (q i) (q j)=s^2
      (∃ i j, E i j) ∧ ∀ i j, E i j →
        let R := Relation.ReflTransGen E i
        (∃ k, R k ∧ (q k).1=0) ∧ (∃ k, R k ∧ (q k).1=1) ∧
        (∃ k, R k ∧ (q k).2=0) ∧ (∃ k, R k ∧ (q k).2=1) := by sorry
end CirclePackingConstants
