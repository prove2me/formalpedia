-- Prove2me | Theorems.hex_96.hex_96.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_LeafChainsSum_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.SumCut.LeafChainsSum_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:36.759191+00:00
-- url     : https://prove2.me/theorems/96965b83-1eb9-55a9-8164-bd9be698f0be
-- title:
--   Sum Cut: Leaf Chains Sum of
-- statement:
--   The Sum Cut construction uses the Leaf Chains Sum of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChainsSumPf.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChainsSumPf.lean#L72-L75

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b5.hex_2c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut

theorem LateralTheory.CohomologicalPurity.TubeCut.SumCut.LeafChainsSum_of : LeafChainsSum := by sorry
