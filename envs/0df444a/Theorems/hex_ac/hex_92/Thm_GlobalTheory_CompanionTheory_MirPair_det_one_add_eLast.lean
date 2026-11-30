-- Prove2me | Theorems.hex_ac.hex_92.Thm_GlobalTheory_CompanionTheory_MirPair_det_one_add_eLast
-- name    : GlobalTheory.CompanionTheory.MirPair.det_one_add_eLast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:33:41.350129+00:00
-- url     : https://prove2.me/theorems/ac923e92-3114-534a-bbc4-9bb0ad44732a
-- title:
--   Mir Pair: det one add e Last
-- statement:
--   The Mir Pair construction uses the det one add e Last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShearGLMulVecAndNabsDet.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShearGLMulVecAndNabsDet.lean#L9-L12

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_12.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGLMulVecAndNabsDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair

theorem GlobalTheory.CompanionTheory.MirPair.det_one_add_eLast {k : Type} [Field k] {n : ℕ} (b : Fin (n + 1) → k) :
    (1 + vecMulVec (eLast k n) b).det = 1 + b (Fin.last n) := by sorry
