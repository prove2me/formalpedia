-- Prove2me | Theorems.hex_4d.hex_74.Thm_AnholcerEtAl2026_dichotomy
-- name    : AnholcerEtAl2026.dichotomy
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:33:46.557595+00:00
-- url     : https://prove2.me/theorems/4d7435c8-0440-58a6-8f52-cfc443e6e410
-- title:
--   Corollary 5.5: dichotomy
-- statement:
--   The following are equivalent: $\sigma(G)=\mathbb N$; $\sigma(G)$ is infinite; some infinite word has all prefixes universal; $G$ has an isolated vertex or a $K_2$ component.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Corollary 5.5

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem dichotomy {n : ℕ} (G : SimpleGraph (Fin n)) :
    [spectrum G = Set.univ, (spectrum G).Infinite,
      ∃ f : ℕ → Fin n, ∀ m, Universal G (List.ofFn fun t : Fin m => f t),
      (∃ v, ∀ u, ¬ G.Adj v u) ∨ HasK2Component G].TFAE := by sorry

end AnholcerEtAl2026
