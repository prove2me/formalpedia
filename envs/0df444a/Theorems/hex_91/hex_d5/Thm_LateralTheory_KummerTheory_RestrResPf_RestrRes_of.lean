-- Prove2me | Theorems.hex_91.hex_d5.Thm_LateralTheory_KummerTheory_RestrResPf_RestrRes_of
-- name    : LateralTheory.KummerTheory.RestrResPf.RestrRes_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:22.035482+00:00
-- url     : https://prove2.me/theorems/91d5a4ad-cf5d-5505-b3f3-34be13e64972
-- title:
--   Restr Res Pf: Restr Res of
-- statement:
--   The Restr Res Pf construction uses the Restr Res of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RestrResPf.lean#L28-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RestrResPf.lean#L28-L58

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_72.hex_e9.Def_Development_EtaleCohomology_KummerTheory_RestrResPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RestrResPf

theorem LateralTheory.KummerTheory.RestrResPf.RestrRes_of (hex : LateralTheory.EtaleFoundations.EtaleSheafShortComplexExactIffLocallyLifts) (hres : LateralTheory.EtaleFoundations.EtaleInjectiveResolutionBasicProperties) :
    LateralTheory.KummerTheory.BockCut.RestrRes := by sorry
