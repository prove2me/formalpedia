-- Prove2me | Theorems.hex_d8.hex_94.Thm_GlobalTheory_CompanionTheory_BZPhiPhi_unipM_val
-- name    : GlobalTheory.CompanionTheory.BZPhiPhi.unipM_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:44:05.694133+00:00
-- url     : https://prove2.me/theorems/d894d955-420a-5e63-ad8f-791df4ef2ba3
-- title:
--   BZPhi Phi: unip M val
-- statement:
--   The BZPhi Phi construction uses the unip M val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousMatMir.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousMatMir.lean#L21-L22

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPhi
variable (k : Type) [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPhi.unipM_val (n : ℕ) (v : Multiplicative (Fin (n + 1) → k)) :
    ((unipM k n v : Mir k (n + 1)) : GL (Fin (n + 2)) k) = unip k (n + 1) v := by sorry
