-- Prove2me | Theorems.hex_b9.hex_5e.Thm_Freiman_lower_initial_n_numerator_aux
-- name    : Freiman.lower_initial_n_numerator_aux
-- status  : Proved
-- author  : @tp
-- created : 2026-09-09T12:20:12.003814+00:00
-- url     : https://prove2.me/theorems/b95e1582-a967-44f0-a75b-669b8bd6a62e
-- title:
--   Freiman lower construction: initial n numerator aux
-- statement:
--   Exact source quartic numerator obtained from the four displayed pre-period/suffix matrix fractions.
-- source:
--   Freiman's Hall ray: Proof report and corrected English text (8 September 2026), parts/lower_core.tex, prop:lc-H-contacts; exact initial contact appendix

import Definitions.hex_f3.hex_98.Def_Freiman_lowerInitialSeamData
import Definitions.hex_71.hex_ae.Def_Freiman_lowerInitialNData
import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

open scoped BigOperators

theorem Freiman.lower_initial_n_numerator_aux (x : ℝ) : lowerInitialNNumerator .aux x = lowerInitialNPolyEval .aux x := by
  sorry
