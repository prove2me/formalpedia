-- Prove2me | Theorems.hex_8a.hex_bd.Thm_Formalism_MainNotions_S_Inh_amp_cut
-- name    : Formalism.MainNotions.S.Inh.amp_cut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:40:41.046742+00:00
-- url     : https://prove2.me/theorems/8abda5a4-095b-5bd8-92a3-c2bf4d77f8d5
-- title:
--   Inh: amp cut
-- statement:
--   The Inh construction uses the amp cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L353-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L353-L380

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

theorem Formalism.MainNotions.S.Inh.amp_cut (k r N : ℕ) (hk : 4 ≤ k) (L : ℝ) (hL0 : 0 ≤ L) (hL : L + 6 ≤ N) :
    amp_u k r N (1 / 2) ≠ amp_u k r N ((N : ℝ) - 1 / 2) ∧
      HasCut (amp_u k r N (1 / 2)) (amp_u k r N ((N : ℝ) - 1 / 2)) L := by sorry
