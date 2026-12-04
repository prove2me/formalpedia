-- Prove2me | Theorems.hex_ae.hex_21.Thm_PositivityTheory_SiegelWeilFormula_Ald_jepsR_blk
-- name    : PositivityTheory.SiegelWeilFormula.Ald.jepsR_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:07:49.474352+00:00
-- url     : https://prove2.me/theorems/ae218fc0-6cc7-54ec-9c29-28c3dc78461f
-- title:
--   Ald: jeps R blk
-- statement:
--   The Ald construction uses the jeps R blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/BlockIndexInrLast.lean#L155-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/BlockIndexInrLast.lean#L155-L175

import Definitions.hex_73.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Em0Injective
import Definitions.hex_b6.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_BlockIndexInrLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
variable {R : Type*}

theorem PositivityTheory.SiegelWeilFormula.Ald.jepsR_blk [Semiring R] {N n : ℕ} (h : n + 1 = N) (c : R) :
    (Matrix.fromBlocks 0 1 (c • 1) 0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R) =
      blk h (Matrix.fromBlocks 0 1 (c • 1) 0) (Matrix.fromBlocks 0 1 (c • 1) 0) := by sorry
