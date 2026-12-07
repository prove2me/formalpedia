-- Prove2me | Theorems.hex_74.hex_bc.Thm_GlobalTheory_CompanionTheory_BZShell_dpowM_half_cancel
-- name    : GlobalTheory.CompanionTheory.BZShell.dpowM_half_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:45:05.167016+00:00
-- url     : https://prove2.me/theorems/74bc399f-b845-598c-b71c-8758b292de57
-- title:
--   BZShell: dpow M half cancel
-- statement:
--   The BZShell construction uses the dpow M half cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingIteratedDerivative.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingIteratedDerivative.lean#L15-L28

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_85.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairIterPhiMir
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_32.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingIteratedDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult
  GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZShell.dpowM_half_cancel {n : ℕ} (m : ℕ) (p : Mir k n) :
    ((dpowM n (-(m : ℝ) / 2) p : ℂˣ) : ℂ) * ((dpowM n (-(m : ℝ) / 2) p : ℂˣ) : ℂ) *
      ((detChar (Fin (n + 1)) (absPow k (m : ℂ)) (p : GL (Fin (n + 1)) k) : ℂˣ) : ℂ) = 1 := by sorry
