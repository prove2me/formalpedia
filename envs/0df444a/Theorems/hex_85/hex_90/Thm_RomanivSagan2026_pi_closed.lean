-- Prove2me | Theorems.hex_85.hex_90.Thm_RomanivSagan2026_pi_closed
-- name    : RomanivSagan2026.pi_closed
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:49:39.880021+00:00
-- url     : https://prove2.me/theorems/85905e94-ac13-5ae9-a35c-c34e9c4c3be3
-- title:
--   Proposition 1(2): strong clearness is closed under direct products
-- statement:
--   If every factor $R_i$ of a product $\prod_i R_i$ (arbitrary index set) is $\mathrm{SClear}_{ur}$ (respectively $\mathrm{SClear}_{sr}$), then so is the product.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 2, Proposition 1(2)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem pi_closed {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] :
    ((∀ i, ∀ a : R i, IsSClearUR a) → ∀ a : (∀ i, R i), IsSClearUR a) ∧
    ((∀ i, ∀ a : R i, IsSClearSR a) → ∀ a : (∀ i, R i), IsSClearSR a) := by sorry

end RomanivSagan2026
