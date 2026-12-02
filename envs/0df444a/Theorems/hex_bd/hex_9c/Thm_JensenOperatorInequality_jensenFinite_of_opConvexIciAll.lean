-- Prove2me | Theorems.hex_bd.hex_9c.Thm_JensenOperatorInequality_jensenFinite_of_opConvexIciAll
-- name    : JensenOperatorInequality.jensenFinite_of_opConvexIciAll
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:54:44.132857+00:00
-- url     : https://prove2.me/theorems/bd9c91d2-42b7-53f0-81e1-91ad9fa64eb3
-- title:
--   Jensen Operator Inequality: jensen Finite of op Convex Ici All
-- statement:
--   Finite contraction Jensen, including the empty index type.
--
--   Source: arXiv:2607.05492v1, main.tex:945–955, Eq. `eq:jensen-finite`;
--   Hansen–Pedersen (2003), *Jensen's Operator Inequality*, 553–564,
--   DOI: 10.1112/S0024609303002200. This is the continuous `[0, ∞)` version,
--   with uniform operator convexity on Hilbert spaces in universe `u`.
--   The finite index type has an independent universe `v`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityFinite.lean#L148-L165
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityFinite.lean#L148-L165

import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
set_option autoImplicit true
open JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_5f7e89367f_25
attribute [local instance] JensenOperatorInequality._p2m_local_instance_5f7e89367f_26
attribute [local instance] JensenOperatorInequality._p2m_local_instance_5f7e89367f_27
attribute [local instance] JensenOperatorInequality._p2m_local_instance_5f7e89367f_28

theorem JensenOperatorInequality.jensenFinite_of_opConvexIciAll {ι : Type v} [Fintype ι]
    {f : ℝ → ℝ} (hf : OperatorConvexIciAllContNonposAtZero.{u} f)
    (A X : ι → QuantumState.B ℋ)
    (hA : ∀ i, IsSelfAdjoint (A i))
    (hAs : ∀ i, spectrum ℝ (A i) ⊆ Set.Ici (0 : ℝ))
    (hX : ∑ i, star (X i) * X i ≤ 1) :
    cfcR f (∑ i, star (X i) * A i * X i) ≤
      ∑ i, star (X i) * cfcR f (A i) * X i := by sorry
