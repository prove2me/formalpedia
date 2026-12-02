-- Prove2me | Theorems.hex_56.hex_38.Thm_OperatorGeometricMean_jointlyConcaveOn_operatorPowerMean_pdSet
-- name    : OperatorGeometricMean.jointlyConcaveOn_operatorPowerMean_pdSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:48.203715+00:00
-- url     : https://prove2.me/theorems/5638b600-9ee3-5802-acd1-ea4d5389ba1a
-- title:
--   Operator Geometric Mean: jointly Concave On operator Power Mean pd Set
-- statement:
--   Theorem 1.1, concave range: the operator `(α, β)`-power mean is jointly concave on
--   strictly positive operators for `0 ≤ α, β ≤ 1`.
--
--   Source: I. Nikoufar, A. Ebadian, M. Eshaghi Gordji, "The simplest proof of Lieb concavity
--   theorem", Advances in Mathematics 248 (2013), 531--533, Theorem 1.1 (concave range).
--   With the operator arguments of the source exchanged, this corresponds to the closed exponent
--   range 0≤α,β≤1 on the positive definite cone.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/OperatorGeometricMean.lean#L69-L99
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/OperatorGeometricMean.lean#L69-L99

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_ff.hex_1f.Def_Quantum_TraceInequality_OperatorGeometricMean
set_option autoImplicit true
open OperatorGeometricMean
universe u
open LownerHeinzTheorem
open GeneralizedPerspectiveFunction
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]

theorem OperatorGeometricMean.jointlyConcaveOn_operatorPowerMean_pdSet
    {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    JointlyConcaveOn pdSet pdSet
      (operatorPowerMean (ℋ := ℋ) α β) := by sorry
