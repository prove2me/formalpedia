-- Prove2me | Theorems.hex_cd.hex_49.Thm_ProbabilityTheory_gammaPDFReal_radial
-- name    : ProbabilityTheory.gammaPDFReal_radial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:37:56.247292+00:00
-- url     : https://prove2.me/theorems/cd4938e4-f174-41cb-a833-83f6653e0cf3
-- title:
--   Probability Theory: gamma PDFReal radial
-- statement:
--   The density factorization in radial coordinates. The Jacobian is the coordinate-simplex
--   factor `t^(card ι - 1)`, not an ambient Euclidean surface-area factor.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L87-L119
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L87-L119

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

theorem ProbabilityTheory.gammaPDFReal_radial [Nonempty ι] {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {u : ι → ℝ} (hu : u ∈ stdSimplexInterior) :
    t ^ (Fintype.card ι - 1) * (∏ i, gammaPDFReal (b i) r (t * u i)) =
      gammaPDFReal (∑ i, b i) r t * dirichletPdfReal b u := by sorry
