-- Prove2me | Theorems.hex_6b.hex_e5.Thm_Sublemma_MO_mo_303955
-- name    : Sublemma.MO.mo_303955
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:23.204928+00:00
-- url     : https://prove2.me/theorems/6be590e0-2679-5030-8a3d-265debd0e8c5
-- title:
--   Sublemma.MO.mo_303955
-- statement:
--   Geuenich, Theorem 8.10 and Remark 8.12, identifies the number of
--   isomorphism classes of i-th tilting summands for the Auslander algebra of
--   K[x]/(x^n), over an algebraically closed field K, with the number of
--   components of the colored braid interval defined below. The conjectured
--   number is the coefficient of t^i in the binomial-Eulerian polynomial.
--   Source: https://mathoverflow.net/questions/303955
--   Reference: https://arxiv.org/abs/1803.10707
--   Credit: @ihor-sokoliuk
-- source:
--   https://mathoverflow.net/questions/303955

import Mathlib
import Definitions.hex_c5.hex_2a.Def_Sublemma_Rem_mo_303955

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_303955 : ∀ n i : ℕ, 1 ≤ i → i ≤ n →
    Nonempty (Component n i ≃ Fin (binomialEulerian n i)) := by sorry
end Sublemma.MO
