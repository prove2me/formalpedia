-- Prove2me | Theorems.hex_a0.hex_81.Thm_GlobalTheory_CompanionTheory_BZMirStep_glEmbMat_castSucc_castSucc
-- name    : GlobalTheory.CompanionTheory.BZMirStep.glEmbMat_castSucc_castSucc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:40:35.788726+00:00
-- url     : https://prove2.me/theorems/a0815a2d-ae87-53a8-b84b-311d8340bc4a
-- title:
--   BZMir Step: gl Emb Mat cast Succ cast Succ
-- statement:
--   The BZMir Step construction uses the gl Emb Mat cast Succ cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L88-L90

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirStep
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZMirStep.glEmbMat_castSucc_castSucc (N : ℕ) (A : Matrix (Fin N) (Fin N) k) (i j : Fin N) :
    glEmbMat k N A (Fin.castSucc i) (Fin.castSucc j) = A i j := by sorry
