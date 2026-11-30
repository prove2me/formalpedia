-- Prove2me | Theorems.hex_8e.hex_12.Thm_LateralTheory_E_ChernClassRootLocalization_etale_first_chern_class_represented_of_cocycle_exists_and_evaluations_unique
-- name    : LateralTheory.E.ChernClassRootLocalization.etale_first_chern_class_represented_of_cocycle_exists_and_evaluations_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:43.139814+00:00
-- url     : https://prove2.me/theorems/8e12691a-212f-570c-9e69-ff784068c243
-- title:
--   Chern Class Root Localization: etale first chern class represented of cocycle exists and evaluations unique
-- statement:
--   The Chern Class Root Localization construction uses the etale first chern class represented of cocycle exists and evaluations unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassRootLocalization.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassRootLocalization.lean#L56-L57

import Definitions.hex_b3.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassSpecialization
import Definitions.hex_2f.hex_25.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsQthRootOfUnitWhenQInvertible
import Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
import Theorems.hex_52.hex_4a.Thm_LateralTheory_E_ChernCocycleExistenceAndUniqueness_etale_first_chern_class_represented_of_cocycle_exists_and_evaluations_unique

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
open LateralTheory LateralTheory.E LateralTheory.E.ChernClassRootLocalization
open LateralTheory.E.CupProductRingLaws LateralTheory.E.ChernCocycleExistenceAndUniqueness

theorem LateralTheory.E.ChernClassRootLocalization.etale_first_chern_class_represented_of_cocycle_exists_and_evaluations_unique (hE : EtaleKummerChernCocycleExists) (hr : LeafRootLoc) : EtaleFirstChernClassRepresentedByChernCocycle := by sorry
