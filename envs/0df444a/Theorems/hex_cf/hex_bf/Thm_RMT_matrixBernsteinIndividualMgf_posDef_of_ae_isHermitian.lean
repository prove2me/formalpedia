-- Prove2me | Theorems.hex_cf.hex_bf.Thm_RMT_matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian
-- name    : RMT.matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:20.065566+00:00
-- url     : https://prove2.me/theorems/cfbf3bd3-addd-5f36-9b3c-ef6f95b427e2
-- title:
--   RMT: matrix Bernstein Individual Mgf pos Def of ae is Hermitian
-- statement:
--   Individual matrix MGFs are positive definite when the summand is Hermitian a.e.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L698-L711
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L698-L711

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72

theorem RMT.matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian {n N : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {l : ℝ} (i : Fin N)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ) :
    (matrixBernsteinIndividualMgf μ X l i).PosDef := by sorry
