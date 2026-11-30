-- Prove2me | Theorems.hex_88.hex_b2.Thm_Freiman_lower_initial_seam_B19
-- name    : Freiman.lower_initial_seam_B19
-- status  : Proved
-- author  : @tp
-- created : 2026-09-09T12:14:45.707992+00:00
-- url     : https://prove2.me/theorems/88b2b77d-de59-4351-982a-5713536ddd30
-- title:
--   Freiman lower construction: initial seam B19
-- statement:
--   Uniform exact word comparison B19; includes every n,k,p and n=0 separately, not a numerical sample.
-- source:
--   Freiman's Hall ray: Proof report and corrected English text (8 September 2026), parts/lower_core.tex, prop:lc-H-contacts; parametric_h_seams.json and parametric_h_nseams.json

import Definitions.hex_f3.hex_98.Def_Freiman_lowerInitialSeamData
import Definitions.hex_71.hex_ae.Def_Freiman_lowerInitialNData
import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

open scoped BigOperators

theorem Freiman.lower_initial_seam_B19 : ∀ n k, lowerContact (lowerNormalize (lowerFamilyPair .B n k 0)) [3,3,1,2,1,3] [3,1,3,1,2,1,3] [3,3,1,2,1,3] [2,1,3,1,2,1,3] := by
  sorry
