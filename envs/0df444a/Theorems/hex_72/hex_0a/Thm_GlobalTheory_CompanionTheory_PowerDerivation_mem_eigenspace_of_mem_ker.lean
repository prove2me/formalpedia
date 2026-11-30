-- Prove2me | Theorems.hex_72.hex_0a.Thm_GlobalTheory_CompanionTheory_PowerDerivation_mem_eigenspace_of_mem_ker
-- name    : GlobalTheory.CompanionTheory.PowerDerivation.mem_eigenspace_of_mem_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:32.538809+00:00
-- url     : https://prove2.me/theorems/720af356-1b99-532c-8743-da97e309b861
-- title:
--   Power Derivation: mem eigenspace of mem ker
-- statement:
--   The Power Derivation construction uses the mem eigenspace of mem ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L96-L104

import Mathlib
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowerDerivation
open Polynomial
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

theorem GlobalTheory.CompanionTheory.PowerDerivation.mem_eigenspace_of_mem_ker (D : Derivation k R R) {z : R} (hz : D z = z)
    (a : LinearMap.ker (D : R →ₗ[k] R)) (n : ℕ) :
    (a : R) * z ^ n ∈ Module.End.eigenspace (D : R →ₗ[k] R) (n : k) := by sorry
