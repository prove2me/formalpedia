-- Prove2me | Theorems.hex_af.hex_78.Thm_GlobalTheory_HkB_LocSplit_conj_mem
-- name    : GlobalTheory.HkB.LocSplit.conj_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:50:26.162523+00:00
-- url     : https://prove2.me/theorems/af7800b7-ea92-53f8-b3c5-0c68d29b6303
-- title:
--   Loc Split: conj mem
-- statement:
--   The Loc Split construction uses the conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/LocSplitProdRight.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/LocSplitProdRight.lean#L35-L40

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

theorem GlobalTheory.HkB.LocSplit.conj_mem {G : Type} [Group G] {J L : Subgroup G} (h : LocSplit J L) {k l : G} (hk : k ∈ J) (hl : l ∈ L) :
    k * l * k⁻¹ ∈ L := by sorry
