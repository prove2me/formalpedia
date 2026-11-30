-- Prove2me | Theorems.hex_61.hex_76.Thm_Formalism_BasicNotions_EatX_of_not
-- name    : Formalism.BasicNotions.EatX_of_not
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:50:20.675084+00:00
-- url     : https://prove2.me/theorems/61768516-0a6a-57d3-affa-388840cfda2f
-- title:
--   Basic Notions: Eat X of not
-- statement:
--   The Basic Notions construction uses the Eat X of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataErr.lean#L145-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataErr.lean#L145-L145

import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators

theorem Formalism.BasicNotions.EatX_of_not {D : D7} (L : SizeData₂ D) (c : ErrC) (j : ℕ) {p : ℕ} (h : ¬ IsCs D p) : EatX L c j p = 0 := by sorry
