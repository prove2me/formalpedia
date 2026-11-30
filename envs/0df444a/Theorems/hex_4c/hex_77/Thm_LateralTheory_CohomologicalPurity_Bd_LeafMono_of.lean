-- Prove2me | Theorems.hex_4c.hex_77.Thm_LateralTheory_CohomologicalPurity_Bd_LeafMono_of
-- name    : LateralTheory.CohomologicalPurity.Bd.LeafMono_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:54.216145+00:00
-- url     : https://prove2.me/theorems/4c775855-333d-5aa9-acf6-31e2b8ea17af
-- title:
--   Bd: Leaf Mono of
-- statement:
--   The Bd construction uses the Leaf Mono of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMonoPf.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMonoPf.lean#L22-L40

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_7e.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafMonoPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd

theorem LateralTheory.CohomologicalPurity.Bd.LeafMono_of : LeafMono := by sorry
