-- Prove2me | Theorems.hex_98.hex_30.Thm_Formalism_MainNotions_S_Inh_product_bound_forces_pos
-- name    : Formalism.MainNotions.S.Inh.product_bound_forces_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:43.532902+00:00
-- url     : https://prove2.me/theorems/983014f0-b05f-5a65-8539-067b952e3910
-- title:
--   Inh: product bound forces pos
-- statement:
--   The Inh construction uses the product bound forces pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L67-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L67-L126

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

theorem Formalism.MainNotions.S.Inh.product_bound_forces_pos (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 C : ℝ)
    (h : ProdBound D large₂ C' Cl Cg cb Cu cT CT C0 0 C) (hy : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) : 0 < C := by sorry
