-- Prove2me | Theorems.hex_cf.hex_2d.Thm_GlobalTheory_CoefficientContraction_coeff_eq_contraction
-- name    : GlobalTheory.CoefficientContraction.coeff_eq_contraction
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:20.69881+00:00
-- url     : https://prove2.me/theorems/cf2dbcf1-5408-4dbf-9b2b-97ff0c7cfdbf
-- title:
--   Coefficient Contraction: coeff eq contraction
-- statement:
--   The Coefficient Contraction construction uses the coeff eq contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/EqZeroOfContractions.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/EqZeroOfContractions.lean#L5-L13

import Mathlib
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfContractions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CoefficientContraction

theorem GlobalTheory.CoefficientContraction.coeff_eq_contraction {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] {κ : Type} [DecidableEq κ] (b : Module.Basis κ ℚ W) (i : κ)
    (t : TensorProduct ℚ V W) :
    TensorProduct.equivFinsuppOfBasisRight b t i
      = TensorProduct.rid ℚ V (LinearMap.lTensor V (b.coord i) t) := by sorry
