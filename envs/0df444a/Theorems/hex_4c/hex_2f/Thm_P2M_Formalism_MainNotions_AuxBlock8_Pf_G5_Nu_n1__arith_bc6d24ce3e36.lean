-- Prove2me | Theorems.hex_4c.hex_2f.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_n1__arith_bc6d24ce3e36
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_n1__arith_bc6d24ce3e36
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:57:41.831665+00:00
-- url     : https://prove2.me/theorems/4c2f38a0-b941-55ec-999d-8989a75c0d33
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf G5 Nu n1  arith bc6d24ce3e36: P2 M Formalism Main Notions Aux Block8 Pf G5 Nu n1  arith bc6d24ce3e36
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf G5 Nu n1  arith bc6d24ce3e36 construction uses the P2 M Formalism Main Notions Aux Block8 Pf G5 Nu n1  arith bc6d24ce3e36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NumData.lean#L75-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NumData.lean#L75-L97

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_n1__arith_bc6d24ce3e36 (C f Nm la X' xn Y b : ℝ) (hC0 : 0 ≤ C) (hf0 : 0 ≤ f) (hN0 : 0 ≤ Nm) (hl0 : 0 ≤ la) (hxn0 : 0 ≤ xn)
    (hC : C ≤ Y) (hf : f ≤ Y) (hN : Nm ≤ Y) (hl : la ≤ Y) (hxn : xn ≤ Y) (hX : 1 ≤ X') (hY : 10 ≤ Y)
    (hb : Y ^ 7 * X' ≤ b) : C * f * (Nm ^ 2 * la + la ^ 2 / Real.log 2) * (X' * xn + 2) ≤ b := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«G5».«Nu».«n1'_arith» := P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_n1__arith_bc6d24ce3e36
