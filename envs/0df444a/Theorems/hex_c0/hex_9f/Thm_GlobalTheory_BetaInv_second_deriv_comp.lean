-- Prove2me | Theorems.hex_c0.hex_9f.Thm_GlobalTheory_BetaInv_second_deriv_comp
-- name    : GlobalTheory.BetaInv.second_deriv_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:00:24.12914+00:00
-- url     : https://prove2.me/theorems/c09f5c5e-eefd-524e-b9ae-b9996248db53
-- title:
--   Beta Inv: second deriv comp
-- statement:
--   The Beta Inv construction uses the second deriv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L49-L71

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_57.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondDerivComp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BetaInv
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

theorem GlobalTheory.BetaInv.second_deriv_comp {F : W → ℂ} {φ : W → W} {x : W} (hF : ContDiffAt ℝ 2 F (φ x)) (hφ : AnalyticAt ℂ φ x)
    (b : W) : DifferentiableAt ℝ (fun w => fderiv ℝ (F ∘ φ) w b) x ∧ ∀ a,
      fderiv ℝ (fun w => fderiv ℝ (F ∘ φ) w b) x a =
        fderiv ℝ (fderiv ℝ F) (φ x) (fderiv ℂ φ x a) (fderiv ℂ φ x b) +
          fderiv ℝ F (φ x) (fderiv ℂ (fderiv ℂ φ) x a b) := by sorry
