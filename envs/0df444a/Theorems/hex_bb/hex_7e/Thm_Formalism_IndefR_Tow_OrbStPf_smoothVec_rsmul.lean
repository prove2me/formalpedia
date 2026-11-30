-- Prove2me | Theorems.hex_bb.hex_7e.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_rsmul
-- name    : Formalism.IndefR.Tow.OrbStPf.smoothVec_rsmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:31:36.825429+00:00
-- url     : https://prove2.me/theorems/bb7ef14e-8267-5637-9618-5d97ee41289c
-- title:
--   Orb St Pf: smooth Vec rsmul
-- statement:
--   The Orb St Pf construction uses the smooth Vec rsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/MemSpanSmoothVec.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/MemSpanSmoothVec.lean#L33-L35

import Definitions.hex_6a.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_DifferentiableUpdate
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_32.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_MemSpanSmoothVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.OrbStPf
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E)) (Lie U : Set (Matrix (Fin n) (Fin n) ℂ))
variable {ρ Lie}

theorem Formalism.IndefR.Tow.OrbStPf.smoothVec_rsmul (c : ℝ) {a : E} (ha : SmoothVec Lie ρ a) : SmoothVec Lie ρ (c • a) := by sorry
