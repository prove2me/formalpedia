-- Prove2me | Theorems.hex_b7.hex_1a.Thm_Formalism_MainNotions_GrowthW_ExpUp_hsN_le
-- name    : Formalism.MainNotions.GrowthW.ExpUp.hsN_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:55.821134+00:00
-- url     : https://prove2.me/theorems/b71a3a13-1b92-5670-b875-89cf7ba59ef9
-- title:
--   Exp Up: hs N le
-- statement:
--   The Exp Up construction uses the hs N le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L72-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L72-L84

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GrowthW Formalism.MainNotions.GrowthW.ExpUp
open Formalism.MainNotions.GrowthW
variable {m : ℕ}

theorem Formalism.MainNotions.GrowthW.ExpUp.hsN_le (A : Matrix (Fin m) (Fin m) ℂ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, ‖A i j‖ ≤ b) :
    hsN A ≤ m * b := by sorry
