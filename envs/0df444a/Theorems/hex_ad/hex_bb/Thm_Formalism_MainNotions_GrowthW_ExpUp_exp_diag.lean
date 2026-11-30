-- Prove2me | Theorems.hex_ad.hex_bb.Thm_Formalism_MainNotions_GrowthW_ExpUp_exp_diag
-- name    : Formalism.MainNotions.GrowthW.ExpUp.exp_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:55.109749+00:00
-- url     : https://prove2.me/theorems/adbb60a0-64fa-5255-8b0d-24049e8e1cf7
-- title:
--   Exp Up: exp diag
-- statement:
--   The Exp Up construction uses the exp diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L56-L60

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

theorem Formalism.MainNotions.GrowthW.ExpUp.exp_diag {X : Matrix (Fin m) (Fin m) ℂ} (hX : SUpper X) (i : Fin m) :
    (NormedSpace.exp X) i i = 1 := by sorry
