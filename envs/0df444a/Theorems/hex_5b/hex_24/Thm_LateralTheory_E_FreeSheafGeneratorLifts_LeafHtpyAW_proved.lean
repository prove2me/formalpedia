-- Prove2me | Theorems.hex_5b.hex_24.Thm_LateralTheory_E_FreeSheafGeneratorLifts_LeafHtpyAW_proved
-- name    : LateralTheory.E.FreeSheafGeneratorLifts.LeafHtpyAW_proved
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:16.543398+00:00
-- url     : https://prove2.me/theorems/5b24b19a-6365-5779-aee1-725ea2a95c8e
-- title:
--   Free Sheaf Generator Lifts: Leaf Htpy AW proved
-- statement:
--   The Free Sheaf Generator Lifts construction uses the Leaf Htpy AW proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L218-L223

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory LateralTheory.E LateralTheory.E.FreeSheafGeneratorLifts

theorem LateralTheory.E.FreeSheafGeneratorLifts.LeafHtpyAW_proved : LateralTheory.E.LeafTwPairUniquePf.LeafHtpyAW := by sorry
