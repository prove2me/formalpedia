-- Prove2me | Theorems.hex_bf.hex_53.Thm_LateralTheory_E_BaseAICPf_Loc_aic_loc
-- name    : LateralTheory.E.BaseAICPf.Loc.aic_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:43.338634+00:00
-- url     : https://prove2.me/theorems/bf53470c-b5b7-5408-82c4-ba1713e55ff4
-- title:
--   Loc: aic loc
-- statement:
--   The Loc construction uses the aic loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgebraicIntegralClosure/AicLoc.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgebraicIntegralClosure/AicLoc.lean#L9-L41

import Mathlib
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_dd.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure_AicLoc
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
open LateralTheory LateralTheory.E LateralTheory.E.BaseAICPf LateralTheory.E.BaseAICPf.Loc

theorem LateralTheory.E.BaseAICPf.Loc.aic_loc {A L : Type} [CommRing A] [CommRing L] [Algebra A L] (M : Submonoid A) [IsLocalization M L]
    (hA : AIC A) : AIC L := by sorry
