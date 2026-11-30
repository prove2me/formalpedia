-- Prove2me | Theorems.hex_d6.hex_ce.Thm_LateralTheory_E_ChernClassRootLocalization_evUnique_of
-- name    : LateralTheory.E.ChernClassRootLocalization.evUnique_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:28:56.480953+00:00
-- url     : https://prove2.me/theorems/d6ce426b-7d4f-5868-b608-9afce8009085
-- title:
--   Chern Class Root Localization: ev Unique of
-- statement:
--   The Chern Class Root Localization construction uses the ev Unique of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassRootLocalization.lean#L40-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassRootLocalization.lean#L40-L54

import Definitions.hex_b3.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassSpecialization
import Definitions.hex_2f.hex_25.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsQthRootOfUnitWhenQInvertible
import Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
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

theorem LateralTheory.E.ChernClassRootLocalization.evUnique_of (hr : LeafRootLoc) : EtaleKummerChernCocycleEvaluationsUnique := by sorry
