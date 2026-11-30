-- Prove2me | Theorems.hex_cb.hex_37.Thm_LateralTheory_CohomologicalPurity_EtalePurity_of_parts
-- name    : LateralTheory.CohomologicalPurity.EtalePurity_of_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:57.740031+00:00
-- url     : https://prove2.me/theorems/cb37cd83-cffd-5730-94e6-bf5abd0b368d
-- title:
--   Cohomological Purity: Etale Purity of parts
-- statement:
--   The Cohomological Purity construction uses the Etale Purity of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurPf.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurPf.lean#L70-L75

import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open PurPf

theorem LateralTheory.CohomologicalPurity.EtalePurity_of_parts (hCl : LeafCl) (hTube : LeafTube) (hN : EtalePurityNaturality) (hP : EtalePurityProjection) (hR : EtalePurityReduction) :
    LeafPur := by sorry
