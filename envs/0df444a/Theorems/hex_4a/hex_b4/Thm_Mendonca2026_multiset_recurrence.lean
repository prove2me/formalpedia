-- Prove2me | Theorems.hex_4a.hex_b4.Thm_Mendonca2026_multiset_recurrence
-- name    : Mendonca2026.multiset_recurrence
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:49:20.932058+00:00
-- url     : https://prove2.me/theorems/4ab42948-9d4f-5c0c-b5b4-ae4f38a75e71
-- title:
--   Lemma 2: the general-arity recurrence for A over multisets of child defects
-- statement:
--   For q >= 2, j >= 1 and j < q^N, A q (N + 1) j is the sum, over multiplicity vectors m with sum of (a + 1) m_a equal to j and total multiplicity at most q, of the product of multichoose(A q N (a + 1), m_a). Children with defect 0 fill the remaining slots.
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Lemma 2

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem multiset_recurrence (q N j : ℕ) (hq : 2 ≤ q) (hj : 1 ≤ j) (hjN : j < q ^ N) :
    A q (N + 1) j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin j → Fin (j + 1) =>
          ∑ a, (a.val + 1) * (m a).val = j ∧ ∑ a, (m a).val ≤ q),
        ∏ a, Nat.multichoose (A q N (a.val + 1)) (m a).val := by
  sorry

end Mendonca2026
