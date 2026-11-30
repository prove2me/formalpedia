-- Prove2me | Theorems.hex_8f.hex_ac.Thm_LateralTheory_KummerTheory_SHInsepHens_of
-- name    : LateralTheory.KummerTheory.SHInsepHens_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:44.296842+00:00
-- url     : https://prove2.me/theorems/8facbd3b-f95f-5992-8734-757fbb131a48
-- title:
--   Kummer Theory: SHInsep Hens of
-- statement:
--   The Kummer Theory construction uses the SHInsep Hens of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepHensPf.lean#L71-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepHensPf.lean#L71-L94

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_7b.hex_9a.Def_Development_EtaleCohomology_KummerTheory_SHInsepHensPf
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
open GlobalTheory.EtC IsLocalRing Polynomial
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.SHInsepHens_of (hL : SHInsepLoc) : SHInsepHens := by sorry
