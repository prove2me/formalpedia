-- Prove2me | Theorems.hex_cb.hex_fb.Thm_GlobalTheory_CompanionTheory_MirFourier_eq_zero_of_forall_twKer
-- name    : GlobalTheory.CompanionTheory.MirFourier.eq_zero_of_forall_twKer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:28:20.993442+00:00
-- url     : https://prove2.me/theorems/cbfb5b19-9e17-5102-acc7-f226af8e1b4a
-- title:
--   Mir Fourier: eq zero of forall tw Ker
-- statement:
--   The Mir Fourier construction uses the eq zero of forall tw Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothMirabolicKernelEqZero.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothMirabolicKernelEqZero.lean#L17-L36

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_ac.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacterStatement
import Definitions.hex_05.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantSmallBoxesStatement
import Definitions.hex_1d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformTwistedInvarianceOnBallStatement
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedBySmallBoxStatement
import Definitions.hex_b2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicRestrictionUnipotentSmoothStatement
import Definitions.hex_d4.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvertibleMatrixLastLineGivenStatement
import Definitions.hex_c7.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMirabolicKernelEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier

theorem GlobalTheory.CompanionTheory.MirFourier.eq_zero_of_forall_twKer : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Mir k (m + 1)) V), IsSmooth τ → ∀ v : V, v ∈ twKer τ (MirUin k (m + 1)) 1 → (∀ g : GL (Fin (m + 1)) k, τ (levi k (m + 1) g) v ∈ twKer τ (MirUin k (m + 1)) (mirChar k ψ m)) → v = 0 := by sorry
