-- Prove2me | Theorems.hex_a7.hex_fa.Thm_Aird2026_lem_PM_lower
-- name    : Aird2026.lem_PM_lower
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:20:37.816863+00:00
-- url     : https://prove2.me/theorems/a7fad690-0647-594e-9e20-459c54dd8a5c
-- title:
--   At least omega(m) non-invertible generators of PM_n(Z_m)
-- statement:
--   For $n,m\ge 2$, any finite set generating $PM_n(\mathbb Z_m)$ as a monoid contains at least $\omega(m)$ non-invertible elements.
-- source:
--   child lemma of Aird2026.thm_rank_PM

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem Aird2026.lem_PM_lower (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (S : Finset (Aird2026.PMnm n m))
    (hS : Submonoid.closure (S : Set (Aird2026.PMnm n m)) = ⊤) :
    Aird2026.omega m ≤ ((S : Set (Aird2026.PMnm n m)) \ {x | IsUnit x}).ncard := by sorry
