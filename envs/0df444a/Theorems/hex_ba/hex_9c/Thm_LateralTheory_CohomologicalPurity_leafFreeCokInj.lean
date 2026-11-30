-- Prove2me | Theorems.hex_ba.hex_9c.Thm_LateralTheory_CohomologicalPurity_leafFreeCokInj
-- name    : LateralTheory.CohomologicalPurity.leafFreeCokInj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:54:51.976809+00:00
-- url     : https://prove2.me/theorems/ba9cea77-1639-538c-9bb2-a4c618a0e13a
-- title:
--   Cohomological Purity: leaf Free Cok Inj
-- statement:
--   The Cohomological Purity construction uses the leaf Free Cok Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokInjPf.lean#L81-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokInjPf.lean#L81-L142

import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
import Definitions.hex_fc.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.leafFreeCokInj : LeafFreeCokInj := by sorry
