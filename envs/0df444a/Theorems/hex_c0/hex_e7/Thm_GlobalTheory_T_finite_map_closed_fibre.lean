-- Prove2me | Theorems.hex_c0.hex_e7.Thm_GlobalTheory_T_finite_map_closed_fibre
-- name    : GlobalTheory.T.finite_map_closed_fibre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:40:22.992482+00:00
-- url     : https://prove2.me/theorems/c0e70944-6d12-5f08-a10e-96bd97839f9d
-- title:
--   T: finite map closed fibre
-- statement:
--   The T construction uses the finite map closed fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMapClosedFibreStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMapClosedFibreStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMapClosedFibre
import Mathlib
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_d6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMapClosedFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open GlobalTheory GlobalTheory.QCoh
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_map_closed_fibre : ∀ {X Y : Scheme.{0}} (f : Y ⟶ X) (V : X.Opens), IsAffineOpen V → IsAffineOpen (f ⁻¹ᵁ V) → (letI := (f.app V).hom.toAlgebra; Module.Finite Γ(X, V) Γ(Y, f ⁻¹ᵁ V)) → ∀ (x : X), x ∈ V → IsClosed ({x} : Set X) → (f.base ⁻¹' {x}).Finite ∧ ∀ y : Y, f.base y = x → IsClosed ({y} : Set Y) := by sorry
