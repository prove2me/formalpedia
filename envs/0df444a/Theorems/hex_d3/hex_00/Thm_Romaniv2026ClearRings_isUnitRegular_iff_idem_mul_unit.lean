-- Prove2me | Theorems.hex_d3.hex_00.Thm_Romaniv2026ClearRings_isUnitRegular_iff_idem_mul_unit
-- name    : Romaniv2026ClearRings.isUnitRegular_iff_idem_mul_unit
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:34:31.329797+00:00
-- url     : https://prove2.me/theorems/d30047f4-40fc-5a8d-94ba-15771d20eb51
-- title:
--   Unit-regular elements are idempotent times unit
-- statement:
--   r is unit-regular if and only if r = e v with e idempotent and v a unit.
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 1, proof of Proposition prop:equivalence

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem isUnitRegular_iff_idem_mul_unit {R : Type} [Ring R] (r : R) :
    IsUnitRegular r ↔ ∃ e v : R, IsIdempotentElem e ∧ IsUnit v ∧ r = e * v := by sorry

end Romaniv2026ClearRings
