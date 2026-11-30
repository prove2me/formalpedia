-- Prove2me | Theorems.hex_96.hex_ed.Thm_GlobalTheory_CompanionTheory_BZMir_mem_MirUin_iff_mem_derUnipM
-- name    : GlobalTheory.CompanionTheory.BZMir.mem_MirUin_iff_mem_derUnipM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:30:11.821868+00:00
-- url     : https://prove2.me/theorems/96eda53d-ef67-5aa9-a6fd-63320e87d79a
-- title:
--   BZMir: mem Mir Uin iff mem der Unip M
-- statement:
--   The BZMir construction uses the mem Mir Uin iff mem der Unip M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelDerivativeZero.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelDerivativeZero.lean#L10-L41

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMir

theorem GlobalTheory.CompanionTheory.BZMir.mem_MirUin_iff_mem_derUnipM (k : Type) [Field k] (n : ℕ) (g : Mir k n) :
    g ∈ MirUin k n ↔ g ∈ derUnipM k n n := by sorry
