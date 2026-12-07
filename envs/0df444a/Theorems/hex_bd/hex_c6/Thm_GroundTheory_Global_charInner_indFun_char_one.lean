-- Prove2me | Theorems.hex_bd.hex_c6.Thm_GroundTheory_Global_charInner_indFun_char_one
-- name    : GroundTheory.Global.charInner_indFun_char_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:32.290147+00:00
-- url     : https://prove2.me/theorems/bdc62d24-0d2a-535e-a49c-e1da7d6758c8
-- title:
--   Global: char Inner ind Fun char one
-- statement:
--   The Global construction uses the char Inner ind Fun char one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L27-L41

import Mathlib
import Definitions.hex_68.hex_66.Def_GroundTheory_GlobalFields_Artin_Brauer
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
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
open IsDedekindDomain NumberField IntermediateField Filter Topology Set Complex
open GroundTheory GroundTheory.Global
open GroundTheory.LocalField
variable {G : Type*} [Group G] [Fintype G]

theorem GroundTheory.Global.charInner_indFun_char_one (H : Subgroup G) [Fintype H] (l : H →* ℂˣ) :
    charInner G (indFun H.subtype (fun k ↦ (l k : ℂ))) 1 = if l = 1 then 1 else 0 := by sorry
