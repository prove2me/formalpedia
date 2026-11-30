-- Prove2me | Theorems.hex_9f.hex_b1.Thm_RMT_one_add_smul_le_exp_smul_of_posSemidef
-- name    : RMT.one_add_smul_le_exp_smul_of_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:34.088822+00:00
-- url     : https://prove2.me/theorems/9fb1b013-284d-563e-a76c-cc6dae119c9c
-- title:
--   RMT: one add smul le exp smul of pos Semidef
-- statement:
--   The RMT construction uses the one add smul le exp smul of pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1141-L1145
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1141-L1145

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
omit [MeasurableSpace Ω]

theorem RMT.one_add_smul_le_exp_smul_of_posSemidef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {g : ℝ}
    (hA : A.PosSemidef) (hg : 0 ≤ g) :
    1 + g • A ≤ NormedSpace.exp (g • A) := by sorry
