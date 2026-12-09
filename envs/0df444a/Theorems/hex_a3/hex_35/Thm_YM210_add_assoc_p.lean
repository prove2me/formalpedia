-- Prove2me | Theorems.hex_a3.hex_35.Thm_YM210_add_assoc_p
-- name    : YM210.add_assoc_p
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:31:57.611858+00:00
-- url     : https://prove2.me/theorems/a3359a09-03c1-5247-8b03-206df292190a
-- title:
--   Add assoc p (ARR-2026-6MV7WB72BQ88N8AJ)
-- statement:
--   Formalized theorem `YM210.add_assoc_p` from **Strictly Osterwalder-Schrader Reflection-Positive Two-Parameter Anisotropic Blocking Kernel Q_OS(kappa_t, kappa_s) on Four-Dimensional D_4: Exact Schur-Woodbury Equivalence, Gauge-Fixing Independence, and Continuum Maxwell Invariance** (`ARR-2026-6MV7WB72BQ88N8AJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-6MV7WB72BQ88N8AJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strictly Osterwalder-Schrader Reflection-Positive Two-Parameter Anisotropic Blocking Kernel Q_OS(kappa_t, kappa_s) on Four-Dimensional D_4: Exact Schur-Woodbury", AIRR.SCIENCE record ARR-2026-6MV7WB72BQ88N8AJ, https://airr.science/papers/ARR-2026-6MV7WB72BQ88N8AJ/ â€” src/lean/Core.lean#L92-L94

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem YM210.add_assoc_p (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c) := by sorry
