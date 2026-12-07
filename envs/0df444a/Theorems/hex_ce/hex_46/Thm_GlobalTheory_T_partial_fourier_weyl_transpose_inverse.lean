-- Prove2me | Theorems.hex_ce.hex_46.Thm_GlobalTheory_T_partial_fourier_weyl_transpose_inverse
-- name    : GlobalTheory.T.partial_fourier_weyl_transpose_inverse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:14:23.631008+00:00
-- url     : https://prove2.me/theorems/ce468e3c-c7df-5d75-b3b5-cae5e0eb1946
-- title:
--   T: partial fourier weyl transpose inverse
-- statement:
--   The T construction uses the partial fourier weyl transpose inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverseStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverseStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_8c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverseStatement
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

theorem GlobalTheory.T.partial_fourier_weyl_transpose_inverse : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h z : GL (Fin 2) F), dFT ψ Φ (tinv (dg2 (-1) (-1) * z)⁻¹ * w2 * h).val (((dg2 (-1) (-1) * z)⁻¹ : GL (Fin 2) F).val *ᵥ e1) = mp (GeneralLinearGroup.det z) (-2) * mp (GeneralLinearGroup.det h) (-2) * Rpart ψ (Pf Φ h z) := by sorry
