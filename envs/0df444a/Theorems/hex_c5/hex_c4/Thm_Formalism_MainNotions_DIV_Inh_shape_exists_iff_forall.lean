-- Prove2me | Theorems.hex_c5.hex_c4.Thm_Formalism_MainNotions_DIV_Inh_shape_exists_iff_forall
-- name    : Formalism.MainNotions.DIV.Inh.shape_exists_iff_forall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:47.299707+00:00
-- url     : https://prove2.me/theorems/c5c40fa8-07ad-585b-9426-96b6d0eef48e
-- title:
--   Inh: shape exists iff forall
-- statement:
--   The Inh construction uses the shape exists iff forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L169-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L169-L169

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
variable {D : D7}
variable {L : SizeData₂ D} {X : Inst D L}

theorem Formalism.MainNotions.DIV.Inh.shape_exists_iff_forall : (∃ E : Ent D, Shape D L X E) ↔ ∀ E : Ent D, Shape D L X E := by sorry
