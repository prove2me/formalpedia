-- Prove2me | Theorems.hex_9b.hex_4e.Thm_Gabric2026_djp_bound
-- name    : Gabric2026.djp_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:01:09.957725+00:00
-- url     : https://prove2.me/theorems/9b4ebf5e-7675-58ac-ab36-0b35056c5fab
-- title:
--   Droubay, Justin and Pirillo: at most |w| distinct nonempty palindromes
-- statement:
--   Every word w has at most |w| distinct nonempty palindromic factors.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Section 1 (cited from Droubay, Justin and Pirillo)

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem djp_bound {α : Type*} [DecidableEq α] (w : List α) : (palFactors w).card ≤ w.length := by
  sorry

end Gabric2026
