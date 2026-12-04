-- Prove2me | Theorems.hex_5a.hex_e4.Thm_LefebvreLemmas_alg_commuting_idempotents_diff_cube
-- name    : LefebvreLemmas.alg_commuting_idempotents_diff_cube
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:04.367748+00:00
-- url     : https://prove2.me/theorems/5ae414d1-2a02-518a-8bed-d666e2431cdc
-- title:
--   Commuting idempotents diff cube
-- statement:
--   Let $e, f$ be commuting idempotents in a ring ($e^2 = e$, $f^2 = f$, $ef = fe$). Then
--   $(e - f)^3 = e - f$. (Indeed $(e-f)^2 = e + f - 2ef$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard exercise on commuting projections).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_commuting_idempotents_diff_cube {R : Type*} [Ring R] (e f : R) (he : e * e = e) (hf : f * f = f) (hc : e * f = f * e) :
    (e - f) * (e - f) * (e - f) = e - f := by sorry
end LefebvreLemmas
