-- Prove2me | Theorems.hex_8b.hex_33.Thm_GlobalTheory_CompanionTheory_RiemannForm_exists_mulVec_eq_of_orthogonal_ker
-- name    : GlobalTheory.CompanionTheory.RiemannForm.exists_mulVec_eq_of_orthogonal_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:52.33386+00:00
-- url     : https://prove2.me/theorems/8b337594-a289-4da0-b8c2-c78b780b49fc
-- title:
--   Riemann Form: exists mul Vec eq of orthogonal ker
-- statement:
--   The Riemann Form construction uses the exists mul Vec eq of orthogonal ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RiemannFormHermitianLattice.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RiemannFormHermitianLattice.lean#L13-L31

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_57.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RiemannForm

theorem GlobalTheory.CompanionTheory.RiemannForm.exists_mulVec_eq_of_orthogonal_ker {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (hA : Aᵀ = A)
    (y : Fin g → ℝ) (hy : ∀ m, A *ᵥ m = 0 → y ⬝ᵥ m = 0) : ∃ w, A *ᵥ w = y := by sorry
