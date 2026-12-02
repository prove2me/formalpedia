-- Prove2me | Theorems.hex_ad.hex_26.Thm_AnholcerEtAl2026_balanced_blocks
-- name    : AnholcerEtAl2026.balanced_blocks
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:28:51.912814+00:00
-- url     : https://prove2.me/theorems/ad26cb2b-00a7-5112-b803-915aa7a8f0b1
-- title:
--   Theorem 7.1: balanced blocks
-- statement:
--   For $n\ge3$, an edge $ij$ of $G$, any prefix $W_0$ and $T\ge2$ blocks $B_1,\dots,B_T$ in which every agent appears exactly $a_t\ge1$ times, if $2n\,a_T\le(n-2)\sum_{t\le T-2}a_t$ then $W_0B_1\cdots B_T$ is not universal for $G$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 7.1

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem balanced_blocks {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (i j : Fin n)
    (hij : G.Adj i j) (W0 : List (Fin n)) (T : ℕ) (hT : 2 ≤ T) (B : ℕ → List (Fin n))
    (a : ℕ → ℕ) (hB : ∀ t ∈ Icc 1 T, ∀ x, (B t).count x = a t) (ha : ∀ t ∈ Icc 1 T, 1 ≤ a t)
    (hsum : 2 * n * a T ≤ (n - 2) * ∑ t ∈ Icc 1 (T - 2), a t) :
    ¬ Universal G (W0 ++ ((List.range T).map fun t => B (t + 1)).flatten) := by sorry

end AnholcerEtAl2026
