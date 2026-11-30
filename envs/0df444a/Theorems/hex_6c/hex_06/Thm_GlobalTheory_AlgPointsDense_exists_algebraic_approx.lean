-- Prove2me | Theorems.hex_6c.hex_06.Thm_GlobalTheory_AlgPointsDense_exists_algebraic_approx
-- name    : GlobalTheory.AlgPointsDense.exists_algebraic_approx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:22:08.883446+00:00
-- url     : https://prove2.me/theorems/6c06496c-b673-4f9c-8c48-ab2559ae5d4b
-- title:
--   Alg Points Dense: exists algebraic approx
-- statement:
--   The Alg Points Dense construction uses the exists algebraic approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicApproxAlgebraicPoint.lean#L9-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicApproxAlgebraicPoint.lean#L9-L49

import Mathlib
import Definitions.hex_87.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgClosedDenseInCpStatement
import Definitions.hex_73.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicAlgebraicApproximationStatement
import Definitions.hex_b5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemSpecializationStatement
import Definitions.hex_23.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicApproxAlgebraicPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.AlgPointsDense

theorem GlobalTheory.AlgPointsDense.exists_algebraic_approx : ∀ (K : Type) [Field K] [NumberField K] (R : Type) [CommRing R] [Algebra K R] [Algebra.FiniteType K R] (p : ℕ) [Fact p.Prime] (ε : R →+* ℂ_[p]) (s : Finset R) (η : ℝ), 0 < η → ∃ (ι : AlgebraicClosure K →+* ℂ_[p]) (φ : R →ₐ[K] AlgebraicClosure K), ∀ h ∈ s, ‖ι (φ h) - ε h‖ < η := by sorry
