-- Prove2me | Theorems.hex_87.hex_c0.Thm_CatalanHashing_Dynamic_scan_interval_stacks
-- name    : CatalanHashing.Dynamic.scan_interval_stacks
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T06:03:43.278907+00:00
-- url     : https://prove2.me/theorems/87c0a8bd-831d-538b-b07f-530dace284ff
-- title:
--   Active item intervals at a scan boundary in a Catalan placement
-- statement:
--   Consider a placement with the Catalan nesting property, positive item lengths and an empty cell. Scan forward from $t$. At each boundary before reading the first empty cell, there are two lists of item identifiers, $V$ and $H$.
--
--   $V$ consists exactly of items whose first word has been read and whose last word is still to come. It is initially empty. The concatenation of $V$ and $H$ has distinct entries. When $H$ has a head, its interval is the innermost among the still-unclosed intervals containing $t$ whose first cell differs from $t$.
--
--   A first word belongs to an item absent from both lists, with no earlier word seen in the scan. Every subsequent word belongs to the head of the concatenated list. A multiword item's first word pushes its identifier onto $V$. Its last word pops $V$ if possible, and otherwise pops $H$. Singletons and interior words preserve both lists. These facts about item positions supply the interval-order argument in the proof of Lemma A.1.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, Appendix A, proof of Lemma A.1, p. 40 (PDF p. 41), using Definition 3.1.

import Definitions.hex_fe.hex_9b.Def_CatalanHashing_Dynamic_Static

namespace CatalanHashing.Dynamic

theorem scan_interval_stacks {m : ℕ} {ι : Type*} (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (occ : Occupancy m ι) (hpl : IsPlacement len occ) (hnest : CatalanNesting len occ)
    (hempty : ∃ d, occ d = none) (t : Fin m) :
    ∃ V H : ℕ → List ι, V 0 = [] ∧
      ∀ n, (∀ d < n, occ (shift t d) ≠ none) →
        (V n ++ H n).Nodup ∧
        (∀ x, x ∈ V n ↔ ∃ a e, occ a = some (x, 0) ∧ occ e = some (x, len x - 1) ∧
          cdist t a < n ∧ n ≤ cdist t e) ∧
        (∀ w, (H n).head? = some w →
          (∃ a, occ a = some (w, 0) ∧ a ≠ t ∧ InInterval len occ w t) ∧
          (∃ e, occ e = some (w, len w - 1) ∧ n ≤ cdist t e) ∧
          ∀ w', w' ≠ w → (∃ a, occ a = some (w', 0) ∧ a ≠ t ∧ InInterval len occ w' t) →
            (∃ e, occ e = some (w', len w' - 1) ∧ n ≤ cdist t e) →
              StrictSubInterval len occ w w') ∧
        ∀ x j, occ (shift t n) = some (x, j) →
          (j = 0 → x ∉ V n ++ H n ∧ ∀ k < n, ∀ i, occ (shift t k) ≠ some (x, i)) ∧
          (0 < j → (V n ++ H n).head? = some x) ∧
          V (n+1) = (if len x = 1 then V n else if j = 0 then x :: V n
            else if j + 1 = len x then (V n).tail else V n) ∧
          H (n+1) = (if 0 < j ∧ j + 1 = len x ∧ V n = [] then (H n).tail else H n) := by sorry

end CatalanHashing.Dynamic
