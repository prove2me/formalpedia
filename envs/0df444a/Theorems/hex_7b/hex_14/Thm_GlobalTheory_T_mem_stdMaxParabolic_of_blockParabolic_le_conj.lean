-- Prove2me | Theorems.hex_7b.hex_14.Thm_GlobalTheory_T_mem_stdMaxParabolic_of_blockParabolic_le_conj
-- name    : GlobalTheory.T.mem_stdMaxParabolic_of_blockParabolic_le_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:54.725021+00:00
-- url     : https://prove2.me/theorems/7b1422a8-da7a-51bc-a0bd-bb7a4eb2c8a6
-- title:
--   T: mem std Max Parabolic of block Parabolic le conj
-- statement:
--   The T construction uses the mem std Max Parabolic of block Parabolic le conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemStdMaxParabolicOfBlockParabolicLeConjStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemStdMaxParabolicOfBlockParabolicLeConjStatement.lean#L10-L12

import Mathlib
import Definitions.hex_e1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemStdMaxParabolicOfBlockParabolicLeConj
import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRepSubgroupEqZero
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemStdMaxParabolicOfBlockParabolicLeConjStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_stdMaxParabolic_of_blockParabolic_le_conj : ∀ (F : Type) [Field F] {r a b s : ℕ} (h : a + b = r) (d : Fin s → ℕ) (hd : ∑ i, d i = r) (g : GL (Fin r) F),
    parab F (stdBlocks d hd) ≤ conjBy g (stdMaxParab F h) → g ∈ stdMaxParab F h := by sorry
