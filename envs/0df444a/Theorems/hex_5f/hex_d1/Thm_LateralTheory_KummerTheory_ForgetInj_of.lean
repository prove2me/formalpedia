-- Prove2me | Theorems.hex_5f.hex_d1.Thm_LateralTheory_KummerTheory_ForgetInj_of
-- name    : LateralTheory.KummerTheory.ForgetInj_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:11.681545+00:00
-- url     : https://prove2.me/theorems/5fd1166d-d2e4-5342-860d-cc81af7247ab
-- title:
--   Kummer Theory: Forget Inj of
-- statement:
--   The Kummer Theory construction uses the Forget Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ForgetInjPf.lean#L187-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ForgetInjPf.lean#L187-L192

import Definitions.hex_85.hex_55.Def_Development_EtaleCohomology_KummerTheory_InjSlicePf
import Definitions.hex_b7.hex_1f.Def_Development_EtaleCohomology_KummerTheory_ForgetInjPf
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
open LateralTheory LateralTheory.KummerTheory
open LateralTheory.KummerTheory.ForgetInjPf

theorem LateralTheory.KummerTheory.ForgetInj_of : ForgetInj := by sorry
