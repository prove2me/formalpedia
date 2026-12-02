-- Prove2me | Theorems.hex_7a.hex_5e.Thm_LefebvreVariations_corradi_hajnal_two_cycles
-- name    : LefebvreVariations.corradi_hajnal_two_cycles
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:17:32.60868+00:00
-- url     : https://prove2.me/theorems/7a5e50f7-de17-5a38-af98-c4fdbf8482d9
-- title:
--   Lefebvre's variations, No. 288 — on a theme by Corrádi and Hajnal: a graph on at least 6 vertices with minimum degree 4 has two disjoint cycles
-- statement:
--   Let $G$ be a simple graph on $n\ge 6$ vertices with minimum degree at least $4$. Then $G$ contains two vertex-disjoint cycles (each with at least $3$ vertices).
--
--   This is the Corrádi–Hajnal cycle statement (a graph on $n\ge 3k$ vertices with minimum degree $\ge 2k$ has $k$ disjoint cycles) at $k=2$, the first case beyond Dirac's observation that minimum degree $2$ gives one cycle. The case is covered by the Corrádi–Hajnal theorem, so the statement is true; both hypotheses are sharp (for $n=5$, $K_5$ has minimum degree $4$ but no two disjoint cycles).
--
--   **Formalization Note** Same formulation as the parent `corradi_hajnal_extension` with $k=2$ substituted: cycles are given as two disjoint vertex sets of size at least $3$, each carrying a bijection from `ZMod (card)` along which consecutive elements are adjacent. Since the cardinalities are at least $3$, `ZMod (card)` is the usual cyclic index set and no junk case occurs.
--
--   **Why this is a variation.** A variation of the platform problem corradi_hajnal_extension (k disjoint cycles from minimum degree 2k), played at its first case beyond Dirac, k = 2, in the parent's own formulation. The Corradi-Hajnal theorem covers it, so the statement is true; it is a finite-parameter instance a prover can attack with a hand case analysis (n = 6 and n = 7 first). No formal link to the parent is claimed beyond this specialisation.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   K. Corradi and A. Hajnal, On the maximal number of independent circuits in a graph, Acta Math. Acad. Sci. Hungar. 14 (1963), 423-439 (cited from memory; the statement "n >= 3k and minimum degree >= 2k give k disjoint cycles" confirmed by web search in Kierstead-Kostochka-Yeager, arXiv 1601.03791). The statement is the platform parent corradi_hajnal_extension at k = 2.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations
theorem corradi_hajnal_two_cycles (n : ℕ) (hn : 6 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : ∀ v : Fin n, 4 ≤ G.degree v) :
    ∃ (cycles : Fin 2 → Finset (Fin n)),
      (∀ i, 3 ≤ (cycles i).card) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (cycles i) (cycles j)) ∧
      ∀ i, ∃ f : ZMod (cycles i).card → (cycles i),
        Function.Bijective f ∧
        ∀ j : ZMod (cycles i).card,
          G.Adj (f j : Fin n) (f (j + 1) : Fin n) := by sorry
end LefebvreVariations
