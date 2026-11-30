-- Prove2me | Theorems.hex_9a.hex_6f.Thm_SYK_normalizedHamiltonian_add
-- name    : SYK.normalizedHamiltonian_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:48.053591+00:00
-- url     : https://prove2.me/theorems/9a6fba7c-392a-5d09-b316-bd4128ca9710
-- title:
--   SYK: normalized Hamiltonian add
-- statement:
--   The standard Hamiltonian is additive in the Gaussian coordinates.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L103-L109
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L103-L109

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open MeasureTheory
open ProbabilityTheory
open SYK

theorem SYK.normalizedHamiltonian_add
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (g h : CouplingSpace P.N P.q) :
    normalizedHamiltonian P M (g + h) =
      normalizedHamiltonian P M g + normalizedHamiltonian P M h := by sorry
