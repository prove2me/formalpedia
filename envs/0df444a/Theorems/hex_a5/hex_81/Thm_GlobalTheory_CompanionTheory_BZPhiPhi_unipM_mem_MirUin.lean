-- Prove2me | Theorems.hex_a5.hex_81.Thm_GlobalTheory_CompanionTheory_BZPhiPhi_unipM_mem_MirUin
-- name    : GlobalTheory.CompanionTheory.BZPhiPhi.unipM_mem_MirUin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:43:45.608018+00:00
-- url     : https://prove2.me/theorems/a581f2f7-1022-54d3-a384-a2206728dc2f
-- title:
--   BZPhi Phi: unip M mem Mir Uin
-- statement:
--   The BZPhi Phi construction uses the unip M mem Mir Uin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousMatMir.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousMatMir.lean#L24-L26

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

theorem GlobalTheory.CompanionTheory.BZPhiPhi.unipM_mem_MirUin (n : ℕ) (v : Multiplicative (Fin (n + 1) → k)) : unipM k n v ∈ MirUin k (n + 1) := by sorry
