-- Prove2me | Theorems.hex_54.hex_d3.Thm_GlobalTheory_CompanionTheory_BZMirStep_glEmbMat_last_last
-- name    : GlobalTheory.CompanionTheory.BZMirStep.glEmbMat_last_last
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:40:03.04928+00:00
-- url     : https://prove2.me/theorems/54d344ef-d202-5f4f-ba7b-0507089e30e9
-- title:
--   BZMir Step: gl Emb Mat last last
-- statement:
--   The BZMir Step construction uses the gl Emb Mat last last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L100-L102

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

theorem GlobalTheory.CompanionTheory.BZMirStep.glEmbMat_last_last (N : ℕ) (A : Matrix (Fin N) (Fin N) k) :
    glEmbMat k N A (Fin.last N) (Fin.last N) = 1 := by sorry
