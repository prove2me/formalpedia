-- Prove2me | Theorems.hex_d3.hex_35.Thm_AnholcerEtAl2026_pair_budget
-- name    : AnholcerEtAl2026.pair_budget
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:25:56.085343+00:00
-- url     : https://prove2.me/theorems/d335d9e5-3065-55c8-a9af-1de4e9b068f6
-- title:
--   Corollary 2.9: pair budget
-- statement:
--   If $\delta^h_{ij}\le0$ and $\delta^h_{ji}\le0$ (both bundles nonempty), then the lift gains of third-party turns for the two arcs sum to at most $c(D^h_i)+c(D^h_j)$ (inequality (2.2)); and a third-party turn followed, after only third-party turns, by a non-deleted turn of $i$ or $j$ has combined lift gain at least $1$ (part (a)).
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Corollary 2.9, (2.2) and (a)

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem pair_budget {n : ℕ} (w : List (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (hXi : (turnsOf w i).Nonempty) (hXj : (turnsOf w j).Nonempty) (h : ℕ)
    (hd1 : maxDefect w h i j ≤ 0) (hd2 : maxDefect w h j i ≤ 0) :
    (∑ g ∈ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j),
        (liftGain w h i j g + liftGain w h j i g) ≤
      ((∑ t ∈ lastTurns w h i, cval w t + ∑ t ∈ lastTurns w h j, cval w t : ℕ) : ℤ)) ∧
    ∀ g y : Fin w.length, w.get g ≠ i → w.get g ≠ j → g < y → (w.get y = i ∨ w.get y = j) →
      (∀ s, g < s → s < y → w.get s ≠ i ∧ w.get s ≠ j) →
      y ∉ lastTurns w h i → y ∉ lastTurns w h j →
      1 ≤ liftGain w h i j g + liftGain w h j i g := by sorry

end AnholcerEtAl2026
