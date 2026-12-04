-- Prove2me | Theorems.hex_9d.hex_1c.Thm_GlobalTheory_T_rational_points_eq_embedding
-- name    : GlobalTheory.T.rational_points_eq_embedding
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:27:34.416923+00:00
-- url     : https://prove2.me/theorems/9d1cf6db-3a72-5a7a-8739-733940614769
-- title:
--   T: rational points eq embedding
-- statement:
--   The T construction uses the rational points eq embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalPointsEqEmbeddingStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalPointsEqEmbeddingStatement.lean#L12-L13

import Mathlib
import Definitions.hex_2b.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalPointsEqEmbedding
import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_f9.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalPointsEqEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_points_eq_embedding : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (g : GAd σ J), g ∈ ratPts σ J → ∃ η : GRat σ J, g = ratEmb σ J η := by sorry
