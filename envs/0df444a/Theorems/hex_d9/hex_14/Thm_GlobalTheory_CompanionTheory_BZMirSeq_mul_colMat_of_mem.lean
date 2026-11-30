-- Prove2me | Theorems.hex_d9.hex_14.Thm_GlobalTheory_CompanionTheory_BZMirSeq_mul_colMat_of_mem
-- name    : GlobalTheory.CompanionTheory.BZMirSeq.mul_colMat_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:04.353949+00:00
-- url     : https://prove2.me/theorems/d9144f45-b5d2-5a5e-ae3b-485f7b3d69b4
-- title:
--   BZMir Seq: mul col Mat of mem
-- statement:
--   The BZMir Seq construction uses the mul col Mat of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIntertwinerOfEquiv.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIntertwinerOfEquiv.lean#L17-L33

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_36.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlLastRowEq
import Definitions.hex_8e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicBetaSurjective
import Definitions.hex_33.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntertwinerOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirSeq
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZMirSeq.mul_colMat_of_mem {n : ℕ} (h : GL (Fin (n + 1)) k) (hh : h ∈ Mir k n) (v : Fin n → k) :
    (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k) * colMat k n v =
      colMat k n ((blockMat k n (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k)).mulVec v) := by sorry
