-- Prove2me | Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
-- name    : GlobalTheory.HkB.LocSplit.map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:50:56.905407+00:00
-- url     : https://prove2.me/theorems/a8b2b27e-17e0-5a50-b8d0-45ffbd8fd751
-- title:
--   Loc Split: map
-- statement:
--   The Loc Split construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/LocSplitProdRight.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/LocSplitProdRight.lean#L24-L33

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HkB
open Formalism.IndefR.Bridge

theorem GlobalTheory.HkB.LocSplit.map {G H : Type} [Group G] [Group H] {J L : Subgroup G} (h : LocSplit J L) (e : G ≃* H) :
    LocSplit (J.map e.toMonoidHom) (L.map e.toMonoidHom) := by sorry
