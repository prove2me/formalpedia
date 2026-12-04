-- Prove2me | Theorems.hex_c5.hex_6f.Thm_PositivityTheory_SiegelWeilFormula_Ald_blk_transpose
-- name    : PositivityTheory.SiegelWeilFormula.Ald.blk_transpose
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:04:21.434966+00:00
-- url     : https://prove2.me/theorems/c56f14bb-1525-583e-905b-bae11ec298a8
-- title:
--   Ald: blk transpose
-- statement:
--   The Ald construction uses the blk transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/BlockIndexInrLast.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/BlockIndexInrLast.lean#L91-L93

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

theorem PositivityTheory.SiegelWeilFormula.Ald.blk_transpose [Zero R] {N n : ℕ} (h : n + 1 = N) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) : (blk h M P)ᵀ = blk h Mᵀ Pᵀ := by sorry
