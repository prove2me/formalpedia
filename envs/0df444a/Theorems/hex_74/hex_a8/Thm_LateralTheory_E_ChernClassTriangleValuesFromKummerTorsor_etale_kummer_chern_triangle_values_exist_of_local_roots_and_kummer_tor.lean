-- Prove2me | Theorems.hex_74.hex_a8.Thm_LateralTheory_E_ChernClassTriangleValuesFromKummerTorsor_etale_kummer_chern_triangle_values_exist_of_local_roots_and_kummer_tor
-- name    : LateralTheory.E.ChernClassTriangleValuesFromKummerTorsor.etale_kummer_chern_triangle_values_exist_of_local_roots_and_kummer_tor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:55:22.478033+00:00
-- url     : https://prove2.me/theorems/74a8dcc2-18de-52a4-a2ec-2ee33f9dc880
-- title:
--   Chern Class Triangle Values From Kummer Torsor: etale kummer chern triangle values exist of local roots and kummer tor
-- statement:
--   The Chern Class Triangle Values From Kummer Torsor construction uses the etale kummer chern triangle values exist of local roots and kummer tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassValueSecond.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassValueSecond.lean#L10-L13

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_5f.hex_07.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassValueFirst
import Definitions.hex_df.hex_bf.Def_Development_EtaleCohomology_TateTwists_ExistsNaturalEtaleKummerDegreeTwoValueOfRootsKum
import Definitions.hex_0b.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassValueSecond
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
open LateralTheory LateralTheory.E LateralTheory.E.ChernClassTriangleValuesFromKummerTorsor

theorem LateralTheory.E.ChernClassTriangleValuesFromKummerTorsor.etale_kummer_chern_triangle_values_exist_of_local_roots_and_kummer_tor (hr : LateralTheory.E.ChernClassRootLocalization.LeafRootLoc) (hk : LateralTheory.E.CupProductRingLaws.LeafKumTExists) :
    LateralTheory.E.ChernClassExistence.EtaleKummerChernTriangleValuesExistNatural := by sorry
