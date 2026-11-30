-- Prove2me | Theorems.hex_6c.hex_53.Thm_LateralTheory_EWeil_AdicKerPf_nz
-- name    : LateralTheory.EWeil.AdicKerPf.nz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:11.381539+00:00
-- url     : https://prove2.me/theorems/6c53a58f-78bf-5248-affb-61312d3d1ea6
-- title:
--   Adic Ker Pf: nz
-- statement:
--   The Adic Ker Pf construction uses the nz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicKerPf.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicKerPf.lean#L8-L8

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

theorem LateralTheory.EWeil.AdicKerPf.nz (l : ℕ) [Fact l.Prime] (k : ℕ) : NeZero (l ^ k) := by sorry
