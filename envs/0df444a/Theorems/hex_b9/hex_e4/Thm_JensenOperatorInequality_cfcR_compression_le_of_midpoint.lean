-- Prove2me | Theorems.hex_b9.hex_e4.Thm_JensenOperatorInequality_cfcR_compression_le_of_midpoint
-- name    : JensenOperatorInequality.cfcR_compression_le_of_midpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:31.171985+00:00
-- url     : https://prove2.me/theorems/b9e468c4-0760-5c63-92c6-385138e315ee
-- title:
--   Jensen Operator Inequality: cfc R compression le of midpoint
-- statement:
--   Core dilation argument for Theorem 2.5.2 `(i) → (iv)`: compression by a contraction is
--   controlled by the midpoint operator convexity inequality on the doubled space `HSum ℋ`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityIImpIV.lean#L604-L699
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityIImpIV.lean#L604-L699

import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Definitions.hex_5c.hex_43.Def_Quantum_TraceInequality_JensenOperatorInequalityIImpIV
set_option autoImplicit true
set_option linter.style.longLine false
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_29
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_30
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_31
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_34

theorem JensenOperatorInequality.cfcR_compression_le_of_midpoint {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici (0 : ℝ))) (hf0 : f 0 ≤ 0)
    (hmid : ∀ B₁ B₂ : (HSum ℋ →L[ℂ] HSum ℋ), IsSelfAdjoint B₁ → IsSelfAdjoint B₂ →
      spectrum ℝ B₁ ⊆ Set.Ici (0 : ℝ) → spectrum ℝ B₂ ⊆ Set.Ici (0 : ℝ) →
      cfcR (ℋ := HSum ℋ) f ((1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • B₂) ≤
        (1 / 2 : ℝ) • cfcR (ℋ := HSum ℋ) f B₁ + (1 / 2 : ℝ) • cfcR (ℋ := HSum ℋ) f B₂)
    {A X : (ℋ →L[ℂ] ℋ)} (hA : IsSelfAdjoint A) (hAs : spectrum ℝ A ⊆ Set.Ici (0 : ℝ))
    (hX : ‖X‖ ≤ 1) :
    cfcR (ℋ := ℋ) f (star X * A * X) ≤ star X * cfcR (ℋ := ℋ) f A * X := by sorry
