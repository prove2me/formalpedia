-- Prove2me | Theorems.hex_d3.hex_73.Thm_LateralTheory_KummerTheory_TwExtPf_sep
-- name    : LateralTheory.KummerTheory.TwExtPf.sep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:29.569667+00:00
-- url     : https://prove2.me/theorems/d3733261-521f-5fb4-aceb-e69102696daa
-- title:
--   Tw Ext Pf: sep
-- statement:
--   The Tw Ext Pf construction uses the sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwExtPf.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwExtPf.lean#L8-L11

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_90.hex_09.Def_Development_EtaleCohomology_KummerTheory_TwExtPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwExtPf

theorem LateralTheory.KummerTheory.TwExtPf.sep {M : Shv ℤ} {U : Scheme.{0}} (x y : Sec M U)
    (h : Loc U fun V g => Sec.res g x = Sec.res g y) : x = y := by sorry
