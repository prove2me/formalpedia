-- Prove2me | Theorems.hex_80.hex_90.Thm_GlobalTheory_CCRFock_heisOp_eq_sum_mul_pderiv
-- name    : GlobalTheory.CCRFock.heisOp_eq_sum_mul_pderiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:02:41.054912+00:00
-- url     : https://prove2.me/theorems/80909bb6-6887-5b7d-aaa2-dd04cd3b7e12
-- title:
--   CCRFock: heis Op eq sum mul pderiv
-- statement:
--   The CCRFock construction uses the heis Op eq sum mul pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHeisenbergOperatorOfCoordsEqSumMulLeftPderiv.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHeisenbergOperatorOfCoordsEqSumMulLeftPderiv.lean#L22-L36

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorOfCoordsEqSumMulLeftPderiv
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.CCRFock

theorem GlobalTheory.CCRFock.heisOp_eq_sum_mul_pderiv : ∀ {P Q R S : ℕ} (c : Matrix (Ix P Q) (Ix R S) ℂ),
    heisOp c = ∑ l : Ix P Q × Ix R S,
      ((((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * GlobalTheory.CCRFock.coefM (c l.1 l.2) (lineSign l.1 l.2)) •
          LinearMap.mulLeft ℂ (MvPolynomial.X l) +
        (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * GlobalTheory.CCRFock.coefD (c l.1 l.2) (lineSign l.1 l.2)) •
          (MvPolynomial.pderiv l).toLinearMap) := by sorry
