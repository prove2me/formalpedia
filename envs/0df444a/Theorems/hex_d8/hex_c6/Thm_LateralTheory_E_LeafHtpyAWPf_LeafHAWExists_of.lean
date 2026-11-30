-- Prove2me | Theorems.hex_d8.hex_c6.Thm_LateralTheory_E_LeafHtpyAWPf_LeafHAWExists_of
-- name    : LateralTheory.E.LeafHtpyAWPf.LeafHAWExists_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:13.580399+00:00
-- url     : https://prove2.me/theorems/d8c6c412-56c2-5a5b-986b-65f454524292
-- title:
--   Leaf Htpy AWPf: Leaf HAWExists of
-- statement:
--   The Leaf Htpy AWPf construction uses the Leaf HAWExists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L94-L103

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
open LateralTheory.E.FreeSheafGeneratorLifts

theorem LateralTheory.E.LeafHtpyAWPf.LeafHAWExists_of : LateralTheory.E.LeafHtpyAWPf.LeafHAWExists := by sorry
