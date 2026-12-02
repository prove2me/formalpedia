-- Prove2me | Theorems.hex_7f.hex_a0.Thm_GlobalTheory_T_exists_polynomial_projection_invariant
-- name    : GlobalTheory.T.exists_polynomial_projection_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:06:40.948028+00:00
-- url     : https://prove2.me/theorems/7fa0e7a9-f8e5-5956-b5d0-4c60d4b02ffd
-- title:
--   T: exists polynomial projection invariant
-- statement:
--   The T construction uses the exists polynomial projection invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPolynomialProjectionInvariantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPolynomialProjectionInvariantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_06.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolynomialProjectionInvariant
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_0e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolynomialProjectionInvariantStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_polynomial_projection_invariant : ∀ (K : Type) [Field K] (n : ℕ) (γ : Matrix (Fin n) (Fin n) K) (v : Fin n → K), γ.charpoly.Separable → (∀ y : Fin n → K, ∃ h : K[X], y = aeval γ h *ᵥ v) → ∀ W : Submodule K (Fin n → K), W.map (Matrix.toLin' γ) ≤ W → ∃ π, IsPol γ π ∧ π * π = π ∧ LinearMap.range (Matrix.toLin' π) = W := by sorry
