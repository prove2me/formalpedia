-- Prove2me | Theorems.hex_a1.hex_18.Thm_HollandLeinhardt_card_filter_inter_eq
-- name    : HollandLeinhardt.card_filter_inter_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:27:45.279215+00:00
-- url     : https://prove2.me/theorems/a11812cd-020d-59a3-aa0b-ef455fa29a94
-- title:
--   k-subsets meeting a fixed k-set in j nodes
-- statement:
--   Let $V$ be a finite set with $g$ elements and $K \subseteq V$ a set with $k$ elements. For every $j$, the number of $k$-subsets $L \subseteq V$ with $|K \cap L| = j$ is
--   $$\#\{L \subseteq V : |L| = k,\ |K \cap L| = j\} = \binom kj \binom{g - k}{k - j}.$$
--
--   _Role:_ the counting step behind formula (14.16).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Counting.lean#L26-L75

import Mathlib
import Definitions.hex_65.hex_b9.Def_HL_Counting

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem HollandLeinhardt.card_filter_inter_eq {k : ℕ} (K : Finset V) (hK : #K = k) (j : ℕ) :
    #{L ∈ subsets V k | #(K ∩ L) = j} = k.choose j * (Fintype.card V - k).choose (k - j) := by sorry
