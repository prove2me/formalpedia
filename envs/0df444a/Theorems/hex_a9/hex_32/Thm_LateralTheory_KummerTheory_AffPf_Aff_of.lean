-- Prove2me | Theorems.hex_a9.hex_32.Thm_LateralTheory_KummerTheory_AffPf_Aff_of
-- name    : LateralTheory.KummerTheory.AffPf.Aff_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:25.708442+00:00
-- url     : https://prove2.me/theorems/a9326d2d-29e8-54c7-9d29-1ae324b1f7bd
-- title:
--   Aff Pf: Aff of
-- statement:
--   The Aff Pf construction uses the Aff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LimOfIso.lean#L41-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LimOfIso.lean#L41-L56

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_0c.hex_40.Def_Development_EtaleCohomology_KummerTheory_LimOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AffPf
open LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.AffPf.Aff_of (hR : AffRing) : Aff := by sorry
