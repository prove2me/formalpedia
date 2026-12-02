-- Prove2me | Theorems.hex_a6.hex_fe.Thm_AnholcerEtAl2026_short_words
-- name    : AnholcerEtAl2026.short_words
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:26:46.941168+00:00
-- url     : https://prove2.me/theorems/a6fe5fa9-7897-5940-8622-2251a3478780
-- title:
--   Proposition 4.1: up to n + alpha(G) items
-- statement:
--   Every word in which no agent picks twice is universal for $G$; and if $I$ is an independent set of $G$, every word in which agents outside $I$ pick once, agents in $I$ pick twice, and all turns of agents outside $I$ come before all turns of agents in $I$, is universal for $G$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Proposition 4.1

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem short_words {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ w : List (Fin n), w.Nodup → Universal G w) ∧
    ∀ (I : Finset (Fin n)), G.IsIndepSet (I : Set (Fin n)) → ∀ w : List (Fin n),
      (∀ a ∉ I, w.count a = 1) → (∀ a ∈ I, w.count a = 2) →
      (∀ s t : Fin w.length, w.get s ∉ I → w.get t ∈ I → s < t) → Universal G w := by sorry

end AnholcerEtAl2026
