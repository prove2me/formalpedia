-- Prove2me | Theorems.hex_5c.hex_b3.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocPrd_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafLocPrd_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:55:01.590696+00:00
-- url     : https://prove2.me/theorems/5cb30890-81c4-523f-b463-a954d0146cf2
-- title:
--   Tube Cut: Leaf Loc Prd of
-- statement:
--   The Tube Cut construction uses the Leaf Loc Prd of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocPrdPfX.lean#L24-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocPrdPfX.lean#L24-L81

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_15.hex_a5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocPrdPfX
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafLocPrd_of (hCl : LeafCl) (hPR : LeafPrdRing) (hZ : LeafZ) (hAbv : LeafAbv) (hAN : LeafActNat) : LeafLocPrd := by sorry
