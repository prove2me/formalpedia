-- Prove2me | Theorems.hex_69.hex_ae.Thm_Formalism_MainNotions_S_Inh_sixteen_le_mul_of_stdOfHyp_of_hyp0
-- name    : Formalism.MainNotions.S.Inh.sixteen_le_mul_of_stdOfHyp_of_hyp0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:29.65476+00:00
-- url     : https://prove2.me/theorems/69aea8c4-66d0-55c1-8e5c-3f2a379a47b4
-- title:
--   Inh: sixteen le mul of std Of Hyp of hyp0
-- statement:
--   The Inh construction uses the sixteen le mul of std Of Hyp of hyp0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L54-L65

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

theorem Formalism.MainNotions.S.Inh.sixteen_le_mul_of_stdOfHyp_of_hyp0 (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ : ℝ)
    (h : StdOfHyp D large₂ C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ) (hy : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) :
    16 ≤ Cβ * Ch := by sorry
