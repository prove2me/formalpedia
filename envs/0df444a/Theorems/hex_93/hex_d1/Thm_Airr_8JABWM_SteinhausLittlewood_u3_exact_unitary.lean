-- Prove2me | Theorems.hex_93.hex_d1.Thm_Airr_8JABWM_SteinhausLittlewood_u3_exact_unitary
-- name    : Airr_8JABWM.SteinhausLittlewood.u3_exact_unitary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:10:59.454545+00:00
-- url     : https://prove2.me/theorems/93d1934f-2c4c-527f-82b0-9dd2faf6d266
-- title:
--   U3 exact unitary: Machine-checked exact unitarity: (73*U_3)^* (73*U_3) = 73^2 * I_3 = 5329 * I_3!
-- statement:
--   Machine-checked exact unitarity: (73*U_3)^* (73*U_3) = 73^2 * I_3 = 5329 * I_3!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.u3_exact_unitary` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L395-L399

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.u3_exact_unitary :
    (∀ i : Fin 3, U3gram i i = ⟨5329, 0⟩) ∧
    (∀ i j : Fin 3, i ≠ j → U3gram i j = GInt.zero) := by sorry
