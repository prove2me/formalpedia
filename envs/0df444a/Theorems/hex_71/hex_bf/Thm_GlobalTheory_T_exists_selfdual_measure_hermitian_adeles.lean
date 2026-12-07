-- Prove2me | Theorems.hex_71.hex_bf.Thm_GlobalTheory_T_exists_selfdual_measure_hermitian_adeles
-- name    : GlobalTheory.T.exists_selfdual_measure_hermitian_adeles
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:00:02.449014+00:00
-- url     : https://prove2.me/theorems/71bf2b64-c0aa-5ede-93af-ab498efbdf4f
-- title:
--   T: exists selfdual measure hermitian adeles
-- statement:
--   The T construction uses the exists selfdual measure hermitian adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfdualMeasureHermitianAdelesStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfdualMeasureHermitianAdelesStatement.lean#L10-L11

import Mathlib
import Definitions.hex_2e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianAdeles
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_b4.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianAdelesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_selfdual_measure_hermitian_adeles : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ n : ℕ, ∃ ν : Measure (HermR (AF F) σ n), SdHerm F E σ (AF F) ψ n ν := by sorry
