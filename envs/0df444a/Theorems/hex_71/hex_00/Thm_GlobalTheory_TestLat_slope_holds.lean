-- Prove2me | Theorems.hex_71.hex_00.Thm_GlobalTheory_TestLat_slope_holds
-- name    : GlobalTheory.TestLat.slope_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:57:26.050533+00:00
-- url     : https://prove2.me/theorems/7100c262-04ed-5f0c-b717-16235d63cc4c
-- title:
--   Test Lat: slope holds
-- statement:
--   The Test Lat construction uses the slope holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlopeEHolds.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlopeEHolds.lean#L27-L27

import Mathlib
import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_69.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MaxSlopeSumWeylAndDualWeylLatticesLeStatement
import Definitions.hex_72.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MaxSlopeDualSumWeylLatticesLeStatement
import Definitions.hex_94.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefGramSelfDualAfterFieldEmbeddingStatement
import Definitions.hex_84.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlopeEHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.TestLat

theorem GlobalTheory.TestLat.slope_holds : GlobalTheory.TestLat.SlopeK ∧ GlobalTheory.TestLat.SlopeE := by sorry
