-- Prove2me | Theorems.hex_9d.hex_73.Thm_SYK_normalizedHamiltonian_self_adjoint
-- name    : SYK.normalizedHamiltonian_self_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:17.340451+00:00
-- url     : https://prove2.me/theorems/9d73d945-3ac2-5ce1-a995-4f54757cbc5e
-- title:
--   SYK: normalized Hamiltonian self adjoint
-- statement:
--   Real Gaussian coefficients give a self-adjoint standard Hamiltonian.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L120-L126
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L120-L126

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

theorem SYK.normalizedHamiltonian_self_adjoint
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (g : CouplingSpace P.N P.q) :
    star (normalizedHamiltonian P M g) =
      normalizedHamiltonian P M g := by sorry
