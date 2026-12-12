-- Prove2me | Theorems.hex_bf.hex_44.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_add_left
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_add_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:54:26.938437+00:00
-- url     : https://prove2.me/theorems/bf44a1fc-8ec9-59f3-ad9d-9cf1fc1e1761
-- title:
--   Dot Fin add left (ARR-2026-4CT475SYD69S1RQJ)
-- statement:
--   Formalized theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_add_left` from **Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), and Exact Algebraic n_twin <= 7 Closure for Vector-Chromatic p-Energy Bounds** (`ARR-2026-4CT475SYD69S1RQJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L81-L87

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_add_left : {d : Nat} → (a b c : Fin d → Int) →
    dotFin (fun i => a i + b i) c = dotFin a c + dotFin b c := by sorry
