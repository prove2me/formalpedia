-- Prove2me | Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
-- name    : SYK.normalizedHamiltonian_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:13.866119+00:00
-- url     : https://prove2.me/theorems/c42ed4cc-a751-57c5-86e2-79af63e518f6
-- title:
--   SYK: normalized Hamiltonian zero
-- statement:
--   The standard Hamiltonian vanishes at the zero coupling vector.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L96-L100
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L96-L100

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

theorem SYK.normalizedHamiltonian_zero
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ)) :
    normalizedHamiltonian P M 0 = 0 := by sorry
