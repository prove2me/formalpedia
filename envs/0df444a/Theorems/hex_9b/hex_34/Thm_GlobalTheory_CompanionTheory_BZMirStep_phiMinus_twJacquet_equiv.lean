-- Prove2me | Theorems.hex_9b.hex_34.Thm_GlobalTheory_CompanionTheory_BZMirStep_phiMinus_twJacquet_equiv
-- name    : GlobalTheory.CompanionTheory.BZMirStep.phiMinus_twJacquet_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:40:02.261161+00:00
-- url     : https://prove2.me/theorems/9b345e8e-a0d7-5a14-a209-9c1af042eb89
-- title:
--   BZMir Step: phi Minus tw Jacquet equiv
-- statement:
--   The BZMir Step construction uses the phi Minus tw Jacquet equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L282-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L282-L290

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

theorem GlobalTheory.CompanionTheory.BZMirStep.phiMinus_twJacquet_equiv : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (m n : ℕ), n ≤ m → ∀ (V : Type) [AddCommGroup V]
    [Module ℂ V] (τ : Representation ℂ (Mir k (m + 1)) V),
    Nonempty (TwJacquet (phiMinus k ψ τ) (derUnipM k m n) (derCharM k ψ m n) ≃ₗ[ℂ]
      TwJacquet τ (derUnipM k (m + 1) n) (derCharM k ψ (m + 1) n)) := by sorry
