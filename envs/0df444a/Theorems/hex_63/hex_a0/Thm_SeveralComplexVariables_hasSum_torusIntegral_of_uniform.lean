-- Prove2me | Theorems.hex_63.hex_a0.Thm_SeveralComplexVariables_hasSum_torusIntegral_of_uniform
-- name    : SeveralComplexVariables.hasSum_torusIntegral_of_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:17.187707+00:00
-- url     : https://prove2.me/theorems/63a02032-e268-42c5-a79e-b4da6d9f1961
-- title:
--   Several Complex Variables: has Sum torus Integral of uniform
-- statement:
--   A uniformly absolutely summable series may be integrated termwise on a torus.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L345-L370
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L345-L370

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem SeveralComplexVariables.hasSum_torusIntegral_of_uniform {d : ℕ} {κ : Type*} [Countable κ]
    {F : κ → (Fin d → ℂ) → E}
    {g : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R : Fin d → ℝ} {a : κ → ℝ}
    (ha : Summable a)
    (hFint : ∀ n, TorusIntegrable (F n) c R)
    (hbound : ∀ n θ, ‖F n (torusMap c R θ)‖ ≤ a n)
    (hsum : ∀ θ, HasSum (fun n => F n (torusMap c R θ)) (g (torusMap c R θ))) :
    HasSum (fun n => torusIntegral (F n) c R) (torusIntegral g c R) := by sorry
