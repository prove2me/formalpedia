-- Prove2me | Theorems.hex_a4.hex_f4.Thm_GlobalTheory_CompanionTheory_RiemannForm_dot_mulVec_symm
-- name    : GlobalTheory.CompanionTheory.RiemannForm.dot_mulVec_symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:27:59.79577+00:00
-- url     : https://prove2.me/theorems/a4f4a6f1-62ee-505b-9c72-ca6af9281573
-- title:
--   Riemann Form: dot mul Vec symm
-- statement:
--   The Riemann Form construction uses the dot mul Vec symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RiemannFormHermitianLattice.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RiemannFormHermitianLattice.lean#L8-L11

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

theorem GlobalTheory.CompanionTheory.RiemannForm.dot_mulVec_symm {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (hA : Aᵀ = A) (a b : Fin g → ℝ) :
    a ⬝ᵥ A *ᵥ b = (A *ᵥ a) ⬝ᵥ b := by sorry
