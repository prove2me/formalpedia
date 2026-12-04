-- Prove2me | Theorems.hex_59.hex_b0.Thm_GlobalTheory_T_continuous_fourier_character_of_matrix
-- name    : GlobalTheory.T.continuous_fourier_character_of_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:57:29.562622+00:00
-- url     : https://prove2.me/theorems/59b0595a-4475-56e9-8242-8c34e2dfc1f5
-- title:
--   T: continuous fourier character of matrix
-- statement:
--   The T construction uses the continuous fourier character of matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFourierCharacterOfMatrixStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFourierCharacterOfMatrixStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f2.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFourierCharacterOfMatrix
import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_ad.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFourierCharacterOfMatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_fourier_character_of_matrix : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (n : ℕ), 2 * n < M → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ T : Matrix (Fin n) (Fin n) E, Continuous (chiT σ ψ T) := by sorry
