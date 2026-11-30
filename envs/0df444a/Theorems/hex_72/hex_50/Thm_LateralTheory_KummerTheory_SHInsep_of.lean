-- Prove2me | Theorems.hex_72.hex_50.Thm_LateralTheory_KummerTheory_SHInsep_of
-- name    : LateralTheory.KummerTheory.SHInsep_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:21:50.207696+00:00
-- url     : https://prove2.me/theorems/72505f26-725d-51ca-b5f7-ffdb3ef2e6f5
-- title:
--   Kummer Theory: SHInsep of
-- statement:
--   The Kummer Theory construction uses the SHInsep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepPf.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepPf.lean#L18-L21

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.SHInsep_of (hL : SHInsepLoc) (hH : SHInsepHens) (hR : SHInsepRes) : SHInsep := by sorry
