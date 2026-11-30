-- Prove2me | Theorems.hex_c7.hex_fa.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_part1
-- name    : LateralTheory.CohomologicalPurity.Thom.GeoPf.part1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:39.911186+00:00
-- url     : https://prove2.me/theorems/c7fade08-de77-5150-9c87-b117c840ed19
-- title:
--   Geo Pf: part1
-- statement:
--   The Geo Pf construction uses the part1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L71-L74

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.GeoPf

theorem LateralTheory.CohomologicalPurity.Thom.GeoPf.part1 (d : ℕ) (R : Type) [CommRing R] : Mono (pr d R).hom := by sorry
