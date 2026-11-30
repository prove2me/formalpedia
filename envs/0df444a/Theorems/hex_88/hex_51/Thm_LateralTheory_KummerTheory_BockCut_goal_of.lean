-- Prove2me | Theorems.hex_88.hex_51.Thm_LateralTheory_KummerTheory_BockCut_goal_of
-- name    : LateralTheory.KummerTheory.BockCut.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:59.936132+00:00
-- url     : https://prove2.me/theorems/88510868-65c1-51dc-9d2a-a0ffac5c986b
-- title:
--   Bock Cut: goal of
-- statement:
--   The Bock Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/BockCut.lean#L114-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/BockCut.lean#L114-L159

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_3a.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocallyLifts
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveHomExtendsAlongQuasiIso
import Definitions.hex_bb.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapOnClasses
import Definitions.hex_2c.hex_09.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapCompCompatible
import Definitions.hex_ca.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleRootsOfUnityReductionMapGenerator
import Definitions.hex_ae.hex_fe.Def_Development_EtaleCohomology_TateTwists_EtaleRestrictScalarsResolutionCompatible
import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.BockCut.goal_of (hD : DerDict) (hL : NatLES) (hX : RedEx) (hE : TwExt) (hEpi : RedEpi) (hS : TwSES) (hR : RedPost)
    (hP : LateralTheory.EtaleFoundations.PrimitiveRootsOfUnityBasicIdentities) : LateralTheory.KummerTheory.Bock := by sorry
