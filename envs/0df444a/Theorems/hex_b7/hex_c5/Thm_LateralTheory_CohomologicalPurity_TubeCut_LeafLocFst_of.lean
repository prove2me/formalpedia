-- Prove2me | Theorems.hex_b7.hex_c5.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocFst_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafLocFst_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:44.944226+00:00
-- url     : https://prove2.me/theorems/b7c52ab5-fc85-5abe-975e-37e52f8e1447
-- title:
--   Tube Cut: Leaf Loc Fst of
-- statement:
--   The Tube Cut construction uses the Leaf Loc Fst of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocFstPf.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocFstPf.lean#L11-L23

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_33.hex_9a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocFstPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafLocFst_of (hZ : LeafZ) : LeafLocFst := by sorry
