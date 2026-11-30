-- Prove2me | Theorems.hex_4f.hex_6d.Thm_LateralTheory_KummerTheory_LHCut_locKer_of
-- name    : LateralTheory.KummerTheory.LHCut.locKer_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:52.999584+00:00
-- url     : https://prove2.me/theorems/4f6d363c-7be4-546b-a1e6-dcfa74d2147c
-- title:
--   LHCut: loc Ker of
-- statement:
--   The LHCut construction uses the loc Ker of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocKerPf.lean#L44-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocKerPf.lean#L44-L88

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_fa.hex_cf.Def_Development_EtaleCohomology_KummerTheory_LocKerPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.locKer_of (hS : StrictHenselization) (hL : LhNat) : LocKer := by sorry
