-- Prove2me | Theorems.hex_c4.hex_39.Thm_GlobalTheory_T_finite_dim_of_annihilating_poly_eigenspaces
-- name    : GlobalTheory.T.finite_dim_of_annihilating_poly_eigenspaces
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:10:25.511898+00:00
-- url     : https://prove2.me/theorems/c439be80-6f18-5d00-8ada-308597d95bb8
-- title:
--   T: finite dim of annihilating poly eigenspaces
-- statement:
--   The T construction uses the finite dim of annihilating poly eigenspaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimOfAnnihilatingPolyEigenspacesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimOfAnnihilatingPolyEigenspacesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimOfAnnihilatingPolyEigenspaces
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_fa.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimOfAnnihilatingPolyEigenspacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_dim_of_annihilating_poly_eigenspaces : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (T : Module.End ℂ M) (V : Submodule ℂ M), (∀ v ∈ V, T v ∈ V) → ∀ p : Polynomial ℂ, p ≠ 0 → (∀ v ∈ V, Polynomial.aeval T p v = 0) → (∀ c : ℂ, FiniteDimensional ℂ (Submodule.span ℂ {v | v ∈ V ∧ T v = c • v})) → FiniteDimensional ℂ V := by sorry
