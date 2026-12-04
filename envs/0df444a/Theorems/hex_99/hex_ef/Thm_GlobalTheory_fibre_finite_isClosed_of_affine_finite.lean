-- Prove2me | Theorems.hex_99.hex_ef.Thm_GlobalTheory_fibre_finite_isClosed_of_affine_finite
-- name    : GlobalTheory.fibre_finite_isClosed_of_affine_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:08:44.032896+00:00
-- url     : https://prove2.me/theorems/99ef4d09-2e89-5194-95bd-7fc5d77f0b78
-- title:
--   Global Theory: fibre finite is Closed of affine finite
-- statement:
--   The Global Theory construction uses the fibre finite is Closed of affine finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMapClosedFibre.lean#L11-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMapClosedFibre.lean#L11-L54

import Mathlib
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_a9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMapClosedFibre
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
open GlobalTheory
set_option backward.isDefEq.respectTransparency.types false

theorem GlobalTheory.fibre_finite_isClosed_of_affine_finite {X Y : Scheme.{0}} (f : Y ⟶ X) (V : X.Opens)
    (hV : IsAffineOpen V) (hU : IsAffineOpen (f ⁻¹ᵁ V))
    (hfin : letI := (f.app V).hom.toAlgebra; Module.Finite Γ(X, V) Γ(Y, f ⁻¹ᵁ V))
    (x : X) (hxV : x ∈ V) (hx : IsClosed ({x} : Set X)) :
    (f.base ⁻¹' {x}).Finite ∧ ∀ y : Y, f.base y = x → IsClosed ({y} : Set Y) := by sorry
