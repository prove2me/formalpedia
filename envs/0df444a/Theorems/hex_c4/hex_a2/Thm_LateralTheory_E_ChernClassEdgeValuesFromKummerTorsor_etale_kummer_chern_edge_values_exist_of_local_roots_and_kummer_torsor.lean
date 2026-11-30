-- Prove2me | Theorems.hex_c4.hex_a2.Thm_LateralTheory_E_ChernClassEdgeValuesFromKummerTorsor_etale_kummer_chern_edge_values_exist_of_local_roots_and_kummer_torsor
-- name    : LateralTheory.E.ChernClassEdgeValuesFromKummerTorsor.etale_kummer_chern_edge_values_exist_of_local_roots_and_kummer_torsor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:54:48.791964+00:00
-- url     : https://prove2.me/theorems/c4a2a29b-b7ec-5063-a932-1245270544ae
-- title:
--   Chern Class Edge Values From Kummer Torsor: etale kummer chern edge values exist of local roots and kummer torsor
-- statement:
--   The Chern Class Edge Values From Kummer Torsor construction uses the etale kummer chern edge values exist of local roots and kummer torsor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassValueFirst.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassValueFirst.lean#L20-L22

import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_76.hex_8e.Def_Development_EtaleCohomology_TateTwists_ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_5f.hex_07.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassValueFirst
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
open LateralTheory LateralTheory.E LateralTheory.E.ChernClassEdgeValuesFromKummerTorsor

theorem LateralTheory.E.ChernClassEdgeValuesFromKummerTorsor.etale_kummer_chern_edge_values_exist_of_local_roots_and_kummer_torsor (hr : LateralTheory.E.ChernClassRootLocalization.LeafRootLoc) (hk : LateralTheory.E.CupProductRingLaws.LeafKumTExists) :
    LateralTheory.E.ChernClassExistence.EtaleKummerChernEdgeValuesExistNatural := by sorry
