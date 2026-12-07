-- Prove2me | Theorems.hex_d6.hex_ea.Thm_GlobalTheory_T_inner_integral_eq_left_partial_fourier
-- name    : GlobalTheory.T.inner_integral_eq_left_partial_fourier
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:13:58.427927+00:00
-- url     : https://prove2.me/theorems/d6eae6b4-62a2-5d9c-9545-347a8f9e5759
-- title:
--   T: inner integral eq left partial fourier
-- statement:
--   The T construction uses the inner integral eq left partial fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralEqLeftPartialFourierStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralEqLeftPartialFourierStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralEqLeftPartialFourier
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralEqLeftPartialFourierStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inner_integral_eq_left_partial_fourier : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), ∀ (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (y h : GL (Fin 2) F), LFS.inn ψ Φ y⁻¹ (w3 * tinv (em h)) = Lpart ψ (Pf Φ h y) := by sorry
