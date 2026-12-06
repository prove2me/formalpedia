-- Prove2me | Theorems.hex_59.hex_01.Thm_GlobalTheory_SymChain_allPositions_holds
-- name    : GlobalTheory.SymChain.allPositions_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:40:19.825943+00:00
-- url     : https://prove2.me/theorems/590120d1-373d-52a8-b7df-d7cf18815f26
-- title:
--   Sym Chain: all Positions holds
-- statement:
--   The Sym Chain construction uses the all Positions holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AllPositionsHolds.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AllPositionsHolds.lean#L13-L18

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_23.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIteratedStatement
import Definitions.hex_c4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainSupportAtOfPatternStatement
import Definitions.hex_8b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainClassAtEveryPositionStatement
import Definitions.hex_d0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainOneIndexAtOfClassSupportStatement
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainUnfoldedPositionExchangeStatement
import Definitions.hex_13.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AllPositionsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
open GlobalTheory GlobalTheory.SymChain

theorem GlobalTheory.SymChain.allPositions_holds : AllPositions := by sorry
