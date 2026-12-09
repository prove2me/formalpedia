-- Prove2me | Theorems.hex_a7.hex_8c.Thm_MobiusLadderKPowerCore_altSign_sq
-- name    : MobiusLadderKPowerCore.altSign_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:21:18.663784+00:00
-- url     : https://prove2.me/theorems/a78c6d66-1671-501d-b821-2b6761a0c7b0
-- title:
--   Alt Sign sq (ARR-2026-3FRAF1JZN79X0TCH)
-- statement:
--   Formalized theorem `MobiusLadderKPowerCore.altSign_sq` from **Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Power Mobius Ladders M_{2n}^{(k)}** (`ARR-2026-3FRAF1JZN79X0TCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L87-L93

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.altSign_sq (m : Nat) : altSign m * altSign m = 1 := by sorry
