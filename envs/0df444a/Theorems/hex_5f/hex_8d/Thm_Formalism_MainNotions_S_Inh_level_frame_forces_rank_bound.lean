-- Prove2me | Theorems.hex_5f.hex_8d.Thm_Formalism_MainNotions_S_Inh_level_frame_forces_rank_bound
-- name    : Formalism.MainNotions.S.Inh.level_frame_forces_rank_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:08:41.315128+00:00
-- url     : https://prove2.me/theorems/5f8d33c2-b26c-5277-aa75-27a39448eb4f
-- title:
--   Inh: level frame forces rank bound
-- statement:
--   The Inh construction uses the level frame forces rank bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L164-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L164-L212

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
variable {eps : ℝ}

theorem Formalism.MainNotions.S.Inh.level_frame_forces_rank_bound (Fm : FamP eps) (C0 : ℝ) (h1 : 1 ≤ C0) (hR : ResidualStandingConditions Fm)
    (pTF : PX.TFrame Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Win Fm C0 x i →
      ((32 * (Fm.D x i).R.rS : ℕ) : ℝ) ≤ Fm.CTu * ((Fm.D x i).R.m : ℝ) := by sorry
