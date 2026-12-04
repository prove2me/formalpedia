-- Prove2me | Theorems.hex_5d.hex_e1.Thm_VHC_CodeScan_graphAddGuard
-- name    : VHC.CodeScan.graphAddGuard
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T20:18:34.535172+00:00
-- url     : https://prove2.me/theorems/5de16603-d2fc-5fb3-b5b0-eb603540c3c9
-- title:
--   A Cook transducer for the domain of the graph-addition reductions
-- statement:
--   A polynomial-time Cook transducer preserves exactly the well-formed unary graph-addition codes and returns the empty word on malformed input. These codes contain two vertex lists, a list of ordered pairs, a budget, and a distinguished vertex.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

theorem VHC.CodeScan.graphAddGuard : ∃ f : List VHC.Sym → List VHC.Sym, CookPvsNP.PolyTimeComputable f ∧ (∀ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, f (VHC.Code.code x) = VHC.Code.code x) ∧ ∀ s, (¬ ∃ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, s = VHC.Code.code x) → f s = [] := by sorry
