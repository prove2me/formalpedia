-- Prove2me | Theorems.hex_5c.hex_a9.Thm_HollandLeinhardt_pairsWith_self
-- name    : HollandLeinhardt.pairsWith_self
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:28:15.126852+00:00
-- url     : https://prove2.me/theorems/5ca99186-15de-5468-a07d-4abd3c9ec30a
-- title:
--   Pairs of k-subsets sharing all k nodes are diagonal
-- statement:
--   For a finite set $V$ and $k \in \mathbb{N}$, the ordered pairs $(K, L)$ of $k$-subsets with $|K \cap L| = k$ are exactly the pairs $(K, K)$:
--   $$\{(K, L) : |K| = |L| = k,\ |K \cap L| = k\} = \{(K, K) : |K| = k\}.$$
--
--   _Role:_ isolates the $j = k$ term in the variance formula.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Counting.lean#L98-L110

import Mathlib
import Definitions.hex_65.hex_b9.Def_HL_Counting

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem HollandLeinhardt.pairsWith_self (k : ℕ) :
    pairsWith V k k = (subsets V k).map ⟨fun K => (K, K), fun _ _ h => (Prod.mk.inj h).1⟩ := by sorry
