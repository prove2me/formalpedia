-- Prove2me | Theorems.hex_a7.hex_a9.Thm_GlobalTheory_T_unitary_jacquet_eigenvector_exists
-- name    : GlobalTheory.T.unitary_jacquet_eigenvector_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:21:10.436498+00:00
-- url     : https://prove2.me/theorems/a7a91bcb-71e8-5a49-b3cc-6de44f27f83c
-- title:
--   T: unitary jacquet eigenvector exists
-- statement:
--   The T construction uses the unitary jacquet eigenvector exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryJacquetEigenvectorExistsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryJacquetEigenvectorExistsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetEigenvectorExists
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_33.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetEigenvectorExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_jacquet_eigenvector_exists : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GU σ n) V), IsUnramInv ϖ σ q → IsAdmissible ρ → ∀ y : V, y ∉ jacU ρ → (∀ k ∈ KU σ n, IsDiagM (k : GL (Fin n) L) → ρ k y - y ∈ jacU ρ) → ∃ (y' : V) (ξ : GU σ n → ℂ), y' ∉ jacU ρ ∧ (∀ t : GU σ n, IsDiagM (t : GL (Fin n) L) → ρ t y' - ξ t • y' ∈ jacU ρ) ∧ ∀ k ∈ KU σ n, IsDiagM (k : GL (Fin n) L) → ξ k = 1 := by sorry
