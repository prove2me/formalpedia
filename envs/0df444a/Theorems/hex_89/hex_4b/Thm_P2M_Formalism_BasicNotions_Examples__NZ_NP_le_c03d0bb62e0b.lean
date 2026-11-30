-- Prove2me | Theorems.hex_89.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__NZ_NP_le_c03d0bb62e0b
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_NP_le_c03d0bb62e0b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:19:16.034356+00:00
-- url     : https://prove2.me/theorems/894b352b-ab58-5477-9963-693b0ad769ef
-- title:
--   P2 M Formalism Basic Notions Examples  NZ NP le c03d0bb62e0b: P2 M Formalism Basic Notions Examples  NZ NP le c03d0bb62e0b
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ NP le c03d0bb62e0b construction uses the P2 M Formalism Basic Notions Examples  NZ NP le c03d0bb62e0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColF.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColF.lean#L37-L43

import Definitions.hex_01.hex_37.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColE
import Definitions.hex_75.hex_07.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical Module
variable {D : D7} (c : LatCmp D) {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts)

theorem P2M_Formalism_BasicNotions_Examples__NZ_NP_le_c03d0bb62e0b (u w hg) : NP X Y K u w hg ≤ (D.gat u w hg).M ⊓ Y.Vram u w hg := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«NP_le» := P2M_Formalism_BasicNotions_Examples__NZ_NP_le_c03d0bb62e0b
