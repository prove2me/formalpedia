-- Prove2me | Theorems.hex_84.hex_48.Thm_Formalism_L2_Theta_rank_X_ne
-- name    : Formalism.L2.Theta.rank_X_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:46:19.315256+00:00
-- url     : https://prove2.me/theorems/84483078-6b21-512f-a539-f11f68ca8373
-- title:
--   Theta: rank X ne
-- statement:
--   The Theta construction uses the rank X ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasChr.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasChr.lean#L109-L112

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {χ χ' : (AE D)ˣ →* Circle} {n m : ℕ}
variable {X : ThetaX D}

theorem Formalism.L2.Theta.rank_X_ne (X : ThetaX D) (j : ℕ) (hj : j < D.R.m) : (D.sp.X j).rank ≠ (D.sp.X (j + 1)).rank := by sorry
