-- Prove2me | Theorems.hex_6b.hex_28.Thm_QEC_Semantics_CompletelyPositive_sum_finset
-- name    : QEC.Semantics.CompletelyPositive.sum_finset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T10:58:13.373095+00:00
-- url     : https://prove2.me/theorems/6b28adf3-93e1-4c9a-899d-6b207ff0482f
-- title:
--   Completely Positive: sum finset
-- statement:
--   The Completely Positive construction uses the sum finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Dynamics/Lindblad.lean#L346-L356
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Dynamics/Lindblad.lean#L346-L356

import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_20.hex_30.Def_QEC_Semantics_Dynamics_LieTrotter
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Definitions.hex_1f.hex_90.Def_QEC_Semantics_Dynamics_Lindblad
set_option autoImplicit false
universe u v
open QEC QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
variable {H : Type u} {ι : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
attribute [local instance] QEC.Semantics.finiteQuantumSystemComplete
open QEC.Semantics.CompletelyPositive
variable {K L : Type u}
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
variable [NormedAddCommGroup L] [InnerProductSpace Complex L] [FiniteQuantumSystem L]

theorem QEC.Semantics.CompletelyPositive.sum_finset {κ : Type*} (s : Finset κ)
    {Φ : κ → Operator H →ₗ[Complex] Operator K}
    (hΦ : ∀ i ∈ s, CompletelyPositive (Φ i)) :
    CompletelyPositive (∑ i ∈ s, Φ i) := by sorry
