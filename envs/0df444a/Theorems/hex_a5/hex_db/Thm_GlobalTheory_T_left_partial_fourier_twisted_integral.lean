-- Prove2me | Theorems.hex_a5.hex_db.Thm_GlobalTheory_T_left_partial_fourier_twisted_integral
-- name    : GlobalTheory.T.left_partial_fourier_twisted_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:21.797481+00:00
-- url     : https://prove2.me/theorems/a5db1a1d-5444-58de-acba-01296d28a40e
-- title:
--   T: left partial fourier twisted integral
-- statement:
--   The T construction uses the left partial fourier twisted integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegralStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegralStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_33.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegralStatement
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

theorem GlobalTheory.T.left_partial_fourier_twisted_integral : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ p : Matrix (Fin 2) (Fin 2) F → ℂ, SB2 p → ∫ u, (ψ u : ℂ) * Lpart ψ (fun M => p ((uni2 (-u)).val * M)) ∂selfDualMeasure ψ = rr ψ p 1 := by sorry
