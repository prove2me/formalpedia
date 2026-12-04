-- Prove2me | Theorems.hex_b7.hex_d1.Thm_VHC_pairwise_margin_encoding_polytime
-- name    : VHC.pairwise_margin_encoding_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T01:23:17.459603+00:00
-- url     : https://prove2.me/theorems/b7d1d6a3-d805-50dd-9347-b70c5dfc0067
-- title:
--   Polynomial-time counting of pairwise voter preferences
-- statement:
--   A deterministic polynomial-time Cook machine outputs the unary count of rankings in which the first candidate appears strictly before the second, with both candidates present. It implements the mission margin definition even on incomplete rankings, repeated candidates, and equal comparison arguments. Malformed encodings map to the empty word.
-- source:
--   VHC.margin and VHC.Prefers in the electoral-control mission definitions. Used by the WeakCondorcet witness checker for Young voter control.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open CookPvsNP VHC

namespace VHC
theorem pairwise_margin_encoding_polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List (List ℕ), f (Code.code x) = Code.code (margin x.2.2 x.1 x.2.1)) ∧
    ∀ w, (¬∃ x : ℕ × ℕ × List (List ℕ), w=Code.code x) → f w=[] := by sorry
end VHC
