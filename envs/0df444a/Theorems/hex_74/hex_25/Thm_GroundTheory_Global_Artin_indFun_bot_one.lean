-- Prove2me | Theorems.hex_74.hex_25.Thm_GroundTheory_Global_Artin_indFun_bot_one
-- name    : GroundTheory.Global.Artin.indFun_bot_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:44:15.464393+00:00
-- url     : https://prove2.me/theorems/742534aa-9e77-5aaa-9924-a53bcddcd904
-- title:
--   Artin: ind Fun bot one
-- statement:
--   The Artin construction uses the ind Fun bot one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Regular.lean#L38-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Regular.lean#L38-L58

import Mathlib
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {G : Type*} [Group G]
variable [Fintype G]

theorem GroundTheory.Global.Artin.indFun_bot_one [Fintype (⊥ : Subgroup G)] :
    indFun (⊥ : Subgroup G).subtype 1 = (Representation.leftRegular ℂ G).character := by sorry
