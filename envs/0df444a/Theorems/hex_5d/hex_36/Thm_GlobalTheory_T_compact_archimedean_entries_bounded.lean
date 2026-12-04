-- Prove2me | Theorems.hex_5d.hex_36.Thm_GlobalTheory_T_compact_archimedean_entries_bounded
-- name    : GlobalTheory.T.compact_archimedean_entries_bounded
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:27:06.802574+00:00
-- url     : https://prove2.me/theorems/5d36dd24-a56a-51ca-8913-1750b15045f3
-- title:
--   T: compact archimedean entries bounded
-- statement:
--   The T construction uses the compact archimedean entries bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactArchimedeanEntriesBoundedStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactArchimedeanEntriesBoundedStatement.lean#L12-L13

import Mathlib
import Definitions.hex_4c.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactArchimedeanEntriesBounded
import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_24.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactArchimedeanEntriesBoundedStatement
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

theorem GlobalTheory.T.compact_archimedean_entries_bounded : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (C : Set (GAd σ J)), IsCompact C → ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ C, ∀ (w : InfinitePlace F) (τ : EmbOver E w) (i j : Fin n), ‖archMat σ J τ (projArch σ J w g) i j‖ ≤ B := by sorry
