-- Prove2me | Theorems.hex_91.hex_ff.Thm_Formalism_MainNotions_DIV_Inh_not_cLarge_of_dl1_eq_five
-- name    : Formalism.MainNotions.DIV.Inh.not_cLarge_of_dl1_eq_five
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:28.427338+00:00
-- url     : https://prove2.me/theorems/91ffa05e-86c4-5b57-acc2-5a5b5efac101
-- title:
--   Inh: not c Large of dl1 eq five
-- statement:
--   The Inh construction uses the not c Large of dl1 eq five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L109-L112

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces

theorem Formalism.MainNotions.DIV.Inh.not_cLarge_of_dl1_eq_five (C : ℝ) (K : Formalism.MainNotions.G.Consts) (ce : ErrC) (hC : 11 ≤ C) (hK : K.dl1 = 5) : ¬ CLarge C C K ce := by sorry
