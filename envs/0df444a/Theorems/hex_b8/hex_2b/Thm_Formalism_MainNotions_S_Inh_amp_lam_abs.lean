-- Prove2me | Theorems.hex_b8.hex_2b.Thm_Formalism_MainNotions_S_Inh_amp_lam_abs
-- name    : Formalism.MainNotions.S.Inh.amp_lam_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:39:23.405913+00:00
-- url     : https://prove2.me/theorems/b82b295c-6aee-5b05-ab47-c0752db03bbe
-- title:
--   Inh: amp lam abs
-- statement:
--   The Inh construction uses the amp lam abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L287-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L287-L308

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

theorem Formalism.MainNotions.S.Inh.amp_lam_abs (k r N M : ℕ) (hN : 1 ≤ N) (hM : M = 9 * (2 * r + k + 1) + 9 * N * (2 * r + k + 1))
    (s : Fin (2 * r + k + 1)) : |amp_lam k r N M s| ≤ 2 * (M : ℝ) := by sorry
