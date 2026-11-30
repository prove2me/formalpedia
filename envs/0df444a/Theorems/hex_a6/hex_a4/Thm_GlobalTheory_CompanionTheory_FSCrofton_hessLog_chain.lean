-- Prove2me | Theorems.hex_a6.hex_a4.Thm_GlobalTheory_CompanionTheory_FSCrofton_hessLog_chain
-- name    : GlobalTheory.CompanionTheory.FSCrofton.hessLog_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T11:40:08.09817+00:00
-- url     : https://prove2.me/theorems/a6a49bb6-7078-4633-b6c6-272c6039d65e
-- title:
--   FSCrofton: hess Log chain
-- statement:
--   The FSCrofton construction uses the hess Log chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplexHessianLogFubiniStudy.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplexHessianLogFubiniStudy.lean#L16-L38

import Mathlib
import Definitions.hex_34.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinCol
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_c3.hex_f1.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_LeviVA
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_d5.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexHessianLogFubiniStudy
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ReciprocityTheory.L2DbarEstimates GlobalTheory.CompanionTheory.FSCrofton Filter Topology
open scoped ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FSCrofton
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.FSCrofton.hessLog_chain {k : ℝ → ℝ} {v : V n → ℝ} {x : V n} (hv : ContDiffAt ℝ 2 v x)
    (hk : ContDiffAt ℝ 2 k (v x)) (j c : Fin n) :
    wd n j (wdb n c (fun y => ((k (v y) : ℝ) : ℂ))) x =
      ((deriv (deriv k) (v x) : ℝ) : ℂ) * wd n j (fun y => ((v y : ℝ) : ℂ)) x *
          conj (wd n c (fun y => ((v y : ℝ) : ℂ)) x) +
        ((deriv k (v x) : ℝ) : ℂ) * wd n j (wdb n c (fun y => ((v y : ℝ) : ℂ))) x := by sorry
