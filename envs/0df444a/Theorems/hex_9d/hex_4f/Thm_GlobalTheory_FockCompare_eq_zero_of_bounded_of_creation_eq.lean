-- Prove2me | Theorems.hex_9d.hex_4f.Thm_GlobalTheory_FockCompare_eq_zero_of_bounded_of_creation_eq
-- name    : GlobalTheory.FockCompare.eq_zero_of_bounded_of_creation_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:22:16.036234+00:00
-- url     : https://prove2.me/theorems/9d4ff7c6-3a89-5883-be9a-f7def63b0ae0
-- title:
--   Fock Compare: eq zero of bounded of creation eq
-- statement:
--   The Fock Compare construction uses the eq zero of bounded of creation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EqZeroOfCreationEqZero.lean#L11-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EqZeroOfCreationEqZero.lean#L11-L67

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_f5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqZeroOfCreationEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockCompare

theorem GlobalTheory.FockCompare.eq_zero_of_bounded_of_creation_eq {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (F : R → ℂ) (hF : Differentiable ℝ F) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) (u u' : R) (a b q : ℝ) (hq : 0 < q)
    (h : ∀ s t : ℝ, fderiv ℝ F (s • u - t • u') u - Complex.I * fderiv ℝ F (s • u - t • u') u' =
      Real.pi * Complex.I * ((a + t * q) - Complex.I * (b + s * q)) * F (s • u - t • u')) :
    F 0 = 0 := by sorry
