-- Prove2me | Theorems.hex_ab.hex_2c.Thm_LateralTheory_KummerTheory_RedEpiPf_RedEpi_of
-- name    : LateralTheory.KummerTheory.RedEpiPf.RedEpi_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:48.598996+00:00
-- url     : https://prove2.me/theorems/ab2cfc3f-27a1-5a04-84cc-9db172b52fa7
-- title:
--   Red Epi Pf: Red Epi of
-- statement:
--   The Red Epi Pf construction uses the Red Epi of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedEpiPf.lean#L18-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedEpiPf.lean#L18-L66

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_cd.hex_54.Def_Development_EtaleCohomology_KummerTheory_RedEpiPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedEpiPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.RedEpiPf.RedEpi_of (h_tw : LateralTheory.EtaleFoundations.EtaleTateTwistSectionsLocallyGenerated) (h_pb : LateralTheory.EtaleFoundations.PrimitiveRootsOfUnityBasicIdentities)
    (h_pl : LateralTheory.EtaleFoundations.EtalePrimitiveRootsExistLocally) (h_me : LateralTheory.EtaleFoundations.EtaleSheafMonoEpiSectionCriteria)
    (h_lb : LateralTheory.EtaleFoundations.EtaleLocalPropertyBasicClosure) : LateralTheory.KummerTheory.BockCut.RedEpi := by sorry
