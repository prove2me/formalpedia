-- Prove2me | Theorems.hex_64.hex_7c.Thm_GlobalTheory_HoweNonsplit_isLocSub_sup
-- name    : GlobalTheory.HoweNonsplit.isLocSub_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:53:34.191018+00:00
-- url     : https://prove2.me/theorems/647c19d9-6d4e-58c4-828f-41fcc4d98a0a
-- title:
--   Howe Nonsplit: is Loc Sub sup
-- statement:
--   The Howe Nonsplit construction uses the is Loc Sub sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocSubSup.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocSubSup.lean#L8-L13

import Mathlib
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSB
import Definitions.hex_bb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HoweNonsplit
open GlobalTheory.WeilM GlobalTheory.HoweAdelic

theorem GlobalTheory.HoweNonsplit.isLocSub_sup {Y G H : Type} [Group G] [Group H] [TopologicalSpace Y] {om : G × H →* Module.End ℂ (Y → ℂ)}
    {N N' : Submodule ℂ (Y → ℂ)} (h : IsLocSub om N) (h' : IsLocSub om N') : IsLocSub om (N ⊔ N') := by sorry
