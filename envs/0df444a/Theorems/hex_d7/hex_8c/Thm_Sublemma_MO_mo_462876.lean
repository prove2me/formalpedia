-- Prove2me | Theorems.hex_d7.hex_8c.Thm_Sublemma_MO_mo_462876
-- name    : Sublemma.MO.mo_462876
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:52.536332+00:00
-- url     : https://prove2.me/theorems/d78c5b4e-df6d-5f0e-bf0e-35c04f62ca90
-- title:
--   A primitive binary matrix with a zero second eigenvalue
-- statement:
--   # A primitive binary matrix with a zero second eigenvalue
--   The question asks about the non-leading spectrum of primitive 0–1 matrices.
--   For the 2 by 2 all-ones matrix, all entries are positive and its
--   characteristic polynomial is X(X-2); thus the non-leading eigenvalue is 0.
--
--   Source: https://mathoverflow.net/questions/462876
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/462876

import Mathlib
import Definitions.hex_e0.hex_81.Def_Sublemma_Rem_mo_462876

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_462876 : (∀ i j, 0 < A i j) ∧
    A.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) := by sorry
end Sublemma.MO
