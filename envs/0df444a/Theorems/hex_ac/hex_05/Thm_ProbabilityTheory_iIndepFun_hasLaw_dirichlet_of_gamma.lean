-- Prove2me | Theorems.hex_ac.hex_05.Thm_ProbabilityTheory_iIndepFun_hasLaw_dirichlet_of_gamma
-- name    : ProbabilityTheory.iIndepFun.hasLaw_dirichlet_of_gamma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:43:35.776697+00:00
-- url     : https://prove2.me/theorems/ac0507f0-8417-5df7-a5a7-6bcb84b6fa22
-- title:
--   i Indep Fun: has Law dirichlet of gamma
-- statement:
--   Gamma normalization constructs a Dirichlet random vector. In particular, take `r = 1`
--   for the unit-rate Gamma-ratio characterization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L239-L247
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L239-L247

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ι → Ω → ℝ} {b : ι → ℝ} {r : ℝ}

theorem ProbabilityTheory.iIndepFun.hasLaw_dirichlet_of_gamma
    (h : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gammaMeasure (b i) r) P)
    (hb : b ∈ mvRealBetaDomain) (hr : 0 < r) :
    HasLaw (fun ω i => X i ω / ∑ j, X j ω) (dirichletMeasure b) P := by sorry
