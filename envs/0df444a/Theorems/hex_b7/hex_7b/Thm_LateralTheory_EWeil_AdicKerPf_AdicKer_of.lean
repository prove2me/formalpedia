-- Prove2me | Theorems.hex_b7.hex_7b.Thm_LateralTheory_EWeil_AdicKerPf_AdicKer_of
-- name    : LateralTheory.EWeil.AdicKerPf.AdicKer_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:09.821896+00:00
-- url     : https://prove2.me/theorems/b77ba74f-bcd1-582d-9bbe-c8ff3d969468
-- title:
--   Adic Ker Pf: Adic Ker of
-- statement:
--   The Adic Ker Pf construction uses the Adic Ker of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicKerPf.lean#L29-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicKerPf.lean#L29-L64

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_39.hex_a2.Def_Development_EtaleCohomology_WeilConjectures_AdicKerPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite GlobalTheory.EtC LateralTheory.KummerTheory
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicKerPf

theorem LateralTheory.EWeil.AdicKerPf.AdicKer_of : LateralTheory.KummerTheory.AdicKer := by sorry
