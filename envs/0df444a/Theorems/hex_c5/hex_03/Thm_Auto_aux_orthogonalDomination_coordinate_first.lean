-- Prove2me | Theorems.hex_c5.hex_03.Thm_Auto_aux_orthogonalDomination_coordinate_first
-- name    : Auto.aux_orthogonalDomination_coordinate_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:38.11912+00:00
-- url     : https://prove2.me/theorems/c503250f-1513-4cf9-a316-d7280e584cef
-- title:
--   Auto: aux orthogonal Domination coordinate first
-- statement:
--   Source label `Auto.orthogonalDomination`; auxiliary for
--    `orthogonalDomination`, giving
--   the first coordinate estimate in the oriented orthonormal basis.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7097-L7123
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7097-L7123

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

theorem Auto.aux_orthogonalDomination_coordinate_first
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (α₀ α₁ x : E)
    (hα₀ : ‖α₀‖ = 1) :
    |inner ℝ x (o.rightAngleRotation α₀)| *
        |inner ℝ α₀ (o.rightAngleRotation α₁)| ≤
      |inner ℝ x α₁| + |inner ℝ x α₀| * |inner ℝ α₀ α₁| := by sorry
