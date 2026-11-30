-- Prove2me | Theorems.hex_7c.hex_3b.Thm_Formalism_MainNotions_S_Inh_amp_stdHyp_sat
-- name    : Formalism.MainNotions.S.Inh.amp_stdHyp_sat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:24.259453+00:00
-- url     : https://prove2.me/theorems/7c3b8649-55c1-5003-8325-70fcb3c0263c
-- title:
--   Inh: amp std Hyp sat
-- statement:
--   The Inh construction uses the amp std Hyp sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L409-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L409-L464

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Inh.amp_stdHyp_sat (Ch Cg : ℝ) (hCh : 0 ≤ Ch) (k r : ℕ) (hk : 4 ≤ k) (ε : Fin (2 * r + k + 1) → Bool) :
    ∃ (lam : Fin (2 * r + k + 1) → ℝ) (u u' : Fin k → ℝ) (b : ℝ),
      IsHCParam u ∧ IsHCParam u' ∧
      StdHyp Ch Cg k r ε lam u u 1 1 1 b ∧ u ≠ u' ∧ StdHyp Ch Cg k r ε lam u u' 1 1 1 b := by sorry
