-- Prove2me | Theorems.hex_be.hex_52.Thm_Formalism_MainNotions_S_Inh_amp_scaledT_forces_CT
-- name    : Formalism.MainNotions.S.Inh.amp_scaledT_forces_CT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:14:48.948388+00:00
-- url     : https://prove2.me/theorems/be528d84-7e2d-417b-a014-17fc4ad6b15e
-- title:
--   Inh: amp scaled T forces CT
-- statement:
--   The Inh construction uses the amp scaled T forces CT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L849-L891
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L849-L891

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

theorem Formalism.MainNotions.S.Inh.amp_scaledT_forces_CT (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT : ℝ)
    (h : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) (hb : 1 < large₂.sc.b) (w : D.what₂.Word)
    (hT : 1 ≤ Tr D w * Bridge.kaS D ^ (2 * D.R.rS)) : ((32 * D.R.rS : ℕ) : ℝ) ≤ CT * (D.R.m : ℝ) := by sorry
