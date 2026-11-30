-- Prove2me | Theorems.hex_4d.hex_45.Thm_LateralTheory_E_LocPf_aic_of_isLocalization
-- name    : LateralTheory.E.LocPf.aic_of_isLocalization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:49.702169+00:00
-- url     : https://prove2.me/theorems/4d4500d3-63be-4e06-ad4e-1b6b810c91a9
-- title:
--   Loc Pf: aic of is Localization
-- statement:
--   The Loc Pf construction uses the aic of is Localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicOfIsLocalization.lean#L32-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicOfIsLocalization.lean#L32-L58

import Definitions.hex_a3.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_NormACPf
import Definitions.hex_d2.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_AicOfIsLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LocPf

theorem LateralTheory.E.LocPf.aic_of_isLocalization {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (hA : GlobalTheory.EtC.AIC A) : GlobalTheory.EtC.AIC B := by sorry
