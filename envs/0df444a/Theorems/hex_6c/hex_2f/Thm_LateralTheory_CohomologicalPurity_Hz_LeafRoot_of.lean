-- Prove2me | Theorems.hex_6c.hex_2f.Thm_LateralTheory_CohomologicalPurity_Hz_LeafRoot_of
-- name    : LateralTheory.CohomologicalPurity.Hz.LeafRoot_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:19.51915+00:00
-- url     : https://prove2.me/theorems/6c2f7841-1cd2-5a4c-8ebe-f7d7c91d0522
-- title:
--   Hz: Leaf Root of
-- statement:
--   The Hz construction uses the Leaf Root of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootPf.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootPf.lean#L24-L41

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.LeafRoot_of (h1 : LeafRootStd) (h2 : LeafRootHens) : LeafRoot := by sorry
