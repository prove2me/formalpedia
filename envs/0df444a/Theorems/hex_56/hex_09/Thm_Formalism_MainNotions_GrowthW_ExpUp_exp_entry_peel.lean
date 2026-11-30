-- Prove2me | Theorems.hex_56.hex_09.Thm_Formalism_MainNotions_GrowthW_ExpUp_exp_entry_peel
-- name    : Formalism.MainNotions.GrowthW.ExpUp.exp_entry_peel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:47:06.558176+00:00
-- url     : https://prove2.me/theorems/560939d5-3809-5637-8db0-df5ad5ee8028
-- title:
--   Exp Up: exp entry peel
-- statement:
--   The Exp Up construction uses the exp entry peel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L49-L54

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

theorem Formalism.MainNotions.GrowthW.ExpUp.exp_entry_peel {X : Matrix (Fin m) (Fin m) ℂ} (hX : SUpper X) (i j : Fin m) :
    (NormedSpace.exp X) i j = ∑ q ∈ range m, ((Nat.factorial (q + 1 + 1) : ℂ)⁻¹) * (X ^ (q + 1 + 1)) i j
      + X i j + (1 : Matrix (Fin m) (Fin m) ℂ) i j := by sorry
