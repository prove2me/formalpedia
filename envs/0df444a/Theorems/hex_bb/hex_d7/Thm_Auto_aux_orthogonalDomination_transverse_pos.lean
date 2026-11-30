-- Prove2me | Theorems.hex_bb.hex_d7.Thm_Auto_aux_orthogonalDomination_transverse_pos
-- name    : Auto.aux_orthogonalDomination_transverse_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:16:41.472946+00:00
-- url     : https://prove2.me/theorems/bbd7cfe7-7bcf-54e5-841c-a92066773771
-- title:
--   Auto: aux orthogonal Domination transverse pos
-- statement:
--   Source label `Auto.orthogonalDomination`; auxiliary for
--    `orthogonalDomination`, proving
--   positivity of the transverse coefficient from linear independence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7060-L7090
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7060-L7090

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_orthogonalDomination_transverse_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (α₀ α₁ : E)
    (hα₀ : ‖α₀‖ = 1) (hα₁ : ‖α₁‖ = 1)
    (hlin : LinearIndependent ℝ ![α₀, α₁]) :
    0 < |inner ℝ α₀ (o.rightAngleRotation α₁)| := by sorry
