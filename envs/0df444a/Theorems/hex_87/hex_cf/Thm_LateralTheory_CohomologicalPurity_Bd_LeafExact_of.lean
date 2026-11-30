-- Prove2me | Theorems.hex_87.hex_cf.Thm_LateralTheory_CohomologicalPurity_Bd_LeafExact_of
-- name    : LateralTheory.CohomologicalPurity.Bd.LeafExact_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:54.398221+00:00
-- url     : https://prove2.me/theorems/87cf841a-3171-5ec4-a3b3-62f1b8eff992
-- title:
--   Bd: Leaf Exact of
-- statement:
--   The Bd construction uses the Leaf Exact of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L138-L140

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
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
open LateralTheory.CohomologicalPurity.Bd

theorem LateralTheory.CohomologicalPurity.Bd.LeafExact_of : LeafExact := by sorry
