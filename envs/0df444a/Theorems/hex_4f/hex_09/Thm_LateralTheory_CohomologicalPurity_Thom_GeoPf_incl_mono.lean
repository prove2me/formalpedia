-- Prove2me | Theorems.hex_4f.hex_09.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_incl_mono
-- name    : LateralTheory.CohomologicalPurity.Thom.GeoPf.incl_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:45.863138+00:00
-- url     : https://prove2.me/theorems/4f092bb2-7400-5eb3-97bf-cf3cfc42d91b
-- title:
--   Geo Pf: incl mono
-- statement:
--   The Geo Pf construction uses the incl mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L62-L69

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

theorem LateralTheory.CohomologicalPurity.Thom.GeoPf.incl_mono (N : ℕ) : Mono (Pj.incl N) := by sorry
