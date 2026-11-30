-- Prove2me | Theorems.hex_7f.hex_52.Thm_LateralTheory_KummerTheory_BockCut_post_comp
-- name    : LateralTheory.KummerTheory.BockCut.post_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:02.718715+00:00
-- url     : https://prove2.me/theorems/7f52d1c7-42a6-527c-b499-e04642a28024
-- title:
--   Bock Cut: post comp
-- statement:
--   The Bock Cut construction uses the post comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/BockCut.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/BockCut.lean#L77-L81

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

theorem LateralTheory.KummerTheory.BockCut.post_comp (hD : DerDict) {R : Type} [CommRing R] (K : Cx R) {F G M : Shv R} (φ : F ⟶ G) (ψ : G ⟶ M) (n : ℤ)
    (x : HK R K F n) : HK.post R K (φ ≫ ψ) n x = HK.post R K ψ n (HK.post R K φ n x) := by sorry
