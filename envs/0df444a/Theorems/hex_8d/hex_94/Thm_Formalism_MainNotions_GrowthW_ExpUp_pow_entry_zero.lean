-- Prove2me | Theorems.hex_8d.hex_94.Thm_Formalism_MainNotions_GrowthW_ExpUp_pow_entry_zero
-- name    : Formalism.MainNotions.GrowthW.ExpUp.pow_entry_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:35.38538+00:00
-- url     : https://prove2.me/theorems/8d94ce26-9235-5b2c-bcdd-fdd30620ef9d
-- title:
--   Exp Up: pow entry zero
-- statement:
--   The Exp Up construction uses the pow entry zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L13-L30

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

theorem Formalism.MainNotions.GrowthW.ExpUp.pow_entry_zero {X : Matrix (Fin m) (Fin m) ℂ} (hX : SUpper X) :
    ∀ (p : ℕ) (i j : Fin m), (j : ℕ) < i + p → (X ^ p) i j = 0 := by sorry
