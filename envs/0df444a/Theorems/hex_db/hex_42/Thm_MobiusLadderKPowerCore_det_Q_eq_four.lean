-- Prove2me | Theorems.hex_db.hex_42.Thm_MobiusLadderKPowerCore_det_Q_eq_four
-- name    : MobiusLadderKPowerCore.det_Q_eq_four
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:23:14.828061+00:00
-- url     : https://prove2.me/theorems/db42ca43-e779-529c-8eb3-0432006cde6a
-- title:
--   Det Q eq four: Exact determinant of Q_{m+1} := P_{m+1} M_6 + P_{m-1} I_2 equals (-1)^{m+1} * 4
-- statement:
--   Exact determinant of Q_{m+1} := P_{m+1} M_6 + P_{m-1} I_2 equals (-1)^{m+1} * 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MobiusLadderKPowerCore.det_Q_eq_four` from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L301-L320

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.det_Q_eq_four (m : Nat) :
    Mat2.det (Mat2.add (Mat2.smul (pell (m + 1)) M6)
                       (Mat2.smul (pellShift (m + 1)) Mat2.id))
    = altSign (m + 1) * 4 := by sorry
