-- Prove2me | Theorems.hex_66.hex_34.Thm_LateralTheory_CohomologicalPurity_Thom_LeafAct_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafAct_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:26.042844+00:00
-- url     : https://prove2.me/theorems/6634a6cb-fb43-56cb-a31d-db5bfaf4d9f4
-- title:
--   Thom: Leaf Act of
-- statement:
--   The Thom construction uses the Leaf Act of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafActPf.lean#L147-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafActPf.lean#L147-L166

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a5.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open ActPf

theorem LateralTheory.CohomologicalPurity.Thom.LeafAct_of : LeafAct := by sorry
