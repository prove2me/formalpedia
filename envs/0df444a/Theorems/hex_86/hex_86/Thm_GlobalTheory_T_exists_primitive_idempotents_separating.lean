-- Prove2me | Theorems.hex_86.hex_86.Thm_GlobalTheory_T_exists_primitive_idempotents_separating
-- name    : GlobalTheory.T.exists_primitive_idempotents_separating
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:31:52.129396+00:00
-- url     : https://prove2.me/theorems/86864e2a-27f7-5ff1-827b-66c777840a34
-- title:
--   T: exists primitive idempotents separating
-- statement:
--   The T construction uses the exists primitive idempotents separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimitiveIdempotentsSeparatingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimitiveIdempotentsSeparatingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_55.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveIdempotentsSeparating
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_74.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveIdempotentsSeparatingStatement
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

theorem GlobalTheory.T.exists_primitive_idempotents_separating : ∀ (K : Type) [Field K] (n : ℕ) (γ : Matrix (Fin n) (Fin n) K), γ.charpoly.Separable → ∃ S : Finset (Matrix (Fin n) (Fin n) K), (∀ e ∈ S, IsPrim γ e) ∧ ∀ x : Fin n → K, x ≠ 0 → ∃ e ∈ S, x ᵥ* e ≠ 0 := by sorry
