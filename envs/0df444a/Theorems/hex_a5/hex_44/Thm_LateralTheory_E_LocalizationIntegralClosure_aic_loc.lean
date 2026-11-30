-- Prove2me | Theorems.hex_a5.hex_44.Thm_LateralTheory_E_LocalizationIntegralClosure_aic_loc
-- name    : LateralTheory.E.LocalizationIntegralClosure.aic_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:11.331771+00:00
-- url     : https://prove2.me/theorems/a544d266-b67c-55cc-84ba-6862b2201550
-- title:
--   Localization Integral Closure: aic loc
-- statement:
--   The Localization Integral Closure construction uses the aic loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalizationIntegralClosure.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalizationIntegralClosure.lean#L8-L42

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_10.hex_12.Def_Development_EtaleCohomology_EtaleSheaves_LocalizationIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocalizationIntegralClosure

theorem LateralTheory.E.LocalizationIntegralClosure.aic_loc (B : Type) [CommRing B] [IsDomain B] (M : Submonoid B) (hB : AIC B) :
    AIC (Localization M) := by sorry
