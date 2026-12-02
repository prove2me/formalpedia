-- Prove2me | Theorems.hex_a1.hex_b0.Thm_AnholcerEtAl2026_spectrum_lower
-- name    : AnholcerEtAl2026.spectrum_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:27:11.822997+00:00
-- url     : https://prove2.me/theorems/a1b01982-f79f-58f5-9639-4bdb8fdcf1c9
-- title:
--   Propositions 4.1 and 4.2: lower bound on the spectrum
-- statement:
--   For $n\ge1$: $\{0,\dots,n+\alpha(G)\}\cup\{2n-1,2n\}\subseteq\sigma(G)$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Propositions 4.1 and 4.2

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem spectrum_lower {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    {m | m ≤ n + G.indepNum} ∪ {2 * n - 1, 2 * n} ⊆ spectrum G := by sorry

end AnholcerEtAl2026
