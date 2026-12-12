-- Prove2me | Theorems.hex_99.hex_94.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_comm
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_comm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:54:47.441225+00:00
-- url     : https://prove2.me/theorems/9994bc18-ff44-50a1-9994-aae32aa691ab
-- title:
--   Dot Fin comm (ARR-2026-4CT475SYD69S1RQJ)
-- statement:
--   Formalized theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_comm` from **Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), and Exact Algebraic n_twin <= 7 Closure for Vector-Chromatic p-Energy Bounds** (`ARR-2026-4CT475SYD69S1RQJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L97-L101

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_comm : {d : Nat} → (a b : Fin d → Int) → dotFin a b = dotFin b a := by sorry
