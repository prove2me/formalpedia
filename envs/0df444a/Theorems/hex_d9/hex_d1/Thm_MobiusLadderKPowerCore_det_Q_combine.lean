-- Prove2me | Theorems.hex_d9.hex_d1.Thm_MobiusLadderKPowerCore_det_Q_combine
-- name    : MobiusLadderKPowerCore.det_Q_combine
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:23:03.017713+00:00
-- url     : https://prove2.me/theorems/d9d1f495-928f-5a13-909f-3355775ed1a4
-- title:
--   Det Q combine (ARR-2026-3FRAF1JZN79X0TCH)
-- statement:
--   Formalized theorem `MobiusLadderKPowerCore.det_Q_combine` from **Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Power Mobius Ladders M_{2n}^{(k)}** (`ARR-2026-3FRAF1JZN79X0TCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L287-L299

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.det_Q_combine (s h p : Int) (hPell : h * h - 2 * p * p = s) :
    ((2 * h + 3 * p) * 0 + p * 1) * ((2 * h + 3 * p) * (-6) + p * 1)
      - ((2 * h + 3 * p) * 1 + p * 0) * ((2 * h + 3 * p) * (-1) + p * 0)
    = s * 4 := by sorry
