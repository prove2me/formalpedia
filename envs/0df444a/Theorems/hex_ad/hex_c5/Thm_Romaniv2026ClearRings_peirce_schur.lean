-- Prove2me | Theorems.hex_ad.hex_c5.Thm_Romaniv2026ClearRings_peirce_schur
-- name    : Romaniv2026ClearRings.peirce_schur
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:32:37.521277+00:00
-- url     : https://prove2.me/theorems/adc5c9ec-fee2-5da9-9d60-b88966e25ff1
-- title:
--   Theorem 4.1: the Peirce-Schur criterion for clear ideals
-- statement:
--   Let e be an idempotent, f = 1 - e and I a two-sided ideal. If every element of eIe is clear in the corner ring eRe and every element of fIf is clear in fRf, then every element of I is clear in R.
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 4, Theorem thm:peirce-schur

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem peirce_schur {R : Type} [Ring R] {e : R} (he : IsIdempotentElem e) (I : TwoSidedIdeal R)
    (h1 : ∀ x ∈ I, IsClear (R := he.Corner) ⟨e * x * e, x, rfl⟩)
    (h2 : ∀ x ∈ I, IsClear (R := he.one_sub.Corner) ⟨(1 - e) * x * (1 - e), x, rfl⟩) :
    IsClearIdeal I := by sorry

end Romaniv2026ClearRings
