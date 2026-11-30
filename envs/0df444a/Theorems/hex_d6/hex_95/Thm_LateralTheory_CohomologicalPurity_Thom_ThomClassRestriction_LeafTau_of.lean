-- Prove2me | Theorems.hex_d6.hex_95.Thm_LateralTheory_CohomologicalPurity_Thom_ThomClassRestriction_LeafTau_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ThomClassRestriction.LeafTau_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:29.254928+00:00
-- url     : https://prove2.me/theorems/d695adf5-4000-5d78-b9de-328a9e6a9240
-- title:
--   Thom Class Restriction: Leaf Tau of
-- statement:
--   The Thom Class Restriction construction uses the Leaf Tau of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauOf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauOf.lean#L8-L10

import Definitions.hex_5e.hex_fd.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauResPf
import Definitions.hex_97.hex_3a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauOf
import Theorems.hex_e4.hex_40.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTau_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ThomClassRestriction

theorem LateralTheory.CohomologicalPurity.Thom.ThomClassRestriction.LeafTau_of (hBd : LeafBd) (hG : LeafGeo) (hPB : LeafPB) (hTl : LeafTail)
    (hU : LeafTauU) (hT : LeafTauTop) : LeafTau := by sorry
