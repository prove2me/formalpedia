-- Prove2me | Theorems.hex_94.hex_c1.Thm_AnholcerEtAl2026_rounds
-- name    : AnholcerEtAl2026.rounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:29:03.788071+00:00
-- url     : https://prove2.me/theorems/94c15628-7347-558c-bcc3-70cacdc253e0
-- title:
--   Corollary 7.2: rounds
-- statement:
--   For $n\ge3$ and $G$ with an edge: $W_0$ followed by $T\ge\lceil 2n/(n-2)\rceil+2$ rounds (permutations of all agents) is never universal; for $n\ge6$, $T\ge5$ rounds suffice; and with blocks of bounded size, not all prefixes of $W_0B_1B_2\cdots$ are universal.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Corollary 7.2

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem rounds {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (hG : ∃ i j, G.Adj i j)
    (W0 : List (Fin n)) :
    (∀ (T : ℕ) (R : ℕ → List (Fin n)), (2 * n + (n - 2) - 1) / (n - 2) + 2 ≤ T →
      (∀ t ∈ Icc 1 T, (R t).Perm (List.finRange n)) →
      ¬ Universal G (W0 ++ ((List.range T).map fun t => R (t + 1)).flatten)) ∧
    (6 ≤ n → ∀ (T : ℕ) (R : ℕ → List (Fin n)), 5 ≤ T →
      (∀ t ∈ Icc 1 T, (R t).Perm (List.finRange n)) →
      ¬ Universal G (W0 ++ ((List.range T).map fun t => R (t + 1)).flatten)) ∧
    (∀ (A : ℕ) (B : ℕ → List (Fin n)) (a : ℕ → ℕ),
      (∀ t, 1 ≤ t → ∀ x, (B t).count x = a t) → (∀ t, 1 ≤ t → 1 ≤ a t ∧ a t ≤ A) →
      ¬ ∀ m, Universal G ((W0 ++ ((List.range m).map fun t => B (t + 1)).flatten).take m)) := by sorry

end AnholcerEtAl2026
