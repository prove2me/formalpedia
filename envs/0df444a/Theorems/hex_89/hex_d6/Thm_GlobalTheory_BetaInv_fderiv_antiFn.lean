-- Prove2me | Theorems.hex_89.hex_d6.Thm_GlobalTheory_BetaInv_fderiv_antiFn
-- name    : GlobalTheory.BetaInv.fderiv_antiFn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:59:15.3202+00:00
-- url     : https://prove2.me/theorems/89d66dd0-992e-5123-8f35-21a32dfe4a21
-- title:
--   Beta Inv: fderiv anti Fn
-- statement:
--   The Beta Inv construction uses the fderiv anti Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L31-L39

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
omit [CompleteSpace W]

theorem GlobalTheory.BetaInv.fderiv_antiFn {F : W → ℂ} {x : W} (h : ∀ b, DifferentiableAt ℝ (fun w => fderiv ℝ F w b) x) (u a : W) :
    fderiv ℝ (antiFn F u) x a = (fderiv ℝ (fun w => fderiv ℝ F w u) x a +
      Complex.I * fderiv ℝ (fun w => fderiv ℝ F w (Complex.I • u)) x a) / 2 := by sorry
