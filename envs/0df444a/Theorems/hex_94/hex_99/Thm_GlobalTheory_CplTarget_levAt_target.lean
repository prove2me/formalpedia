-- Prove2me | Theorems.hex_94.hex_99.Thm_GlobalTheory_CplTarget_levAt_target
-- name    : GlobalTheory.CplTarget.levAt_target
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:31:50.983639+00:00
-- url     : https://prove2.me/theorems/94996a24-1c5b-5302-a56d-14e05f4fd1b8
-- title:
--   Cpl Target: lev At target
-- statement:
--   The Cpl Target construction uses the lev At target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FirstCoupledStepAdelicDatumLawTargetLevel.lean#L47-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FirstCoupledStepAdelicDatumLawTargetLevel.lean#L47-L78

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStepStatement
import Definitions.hex_3d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoupledStepChartLevelAtBadPrimesStatement
import Definitions.hex_29.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoupledStepChartLevelKeepsBaseCosetStatement
import Definitions.hex_8e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterDetCoupledEqProdLocalStatement
import Definitions.hex_46.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepAdelicDatumLawTargetLevel
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.CplTarget
set_option maxHeartbeats 1000000

theorem GlobalTheory.CplTarget.levAt_target : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → MuLaw t u μ dtU → ∀ i hi, i = t.m2 → PtAway A a i hi →
  ∀ β β' (x : UA D i (Nat.le_of_succ_le hi)) (x' x₁' : UA D (i + 1) hi) (κ' : ((St (i + 1) hi).K β').lev.U) p p' p₁',
    x₁'.1 = x'.1 * κ'.1 → IsPtAd A a i (Nat.le_of_succ_le hi) β x p → IsPtAd A a (i + 1) hi β' x' p' →
    IsPtAd A a (i + 1) hi β' x₁' p₁' → ∀ w,
    muOf t u μ dtU (i + 1) (Matrix.GeneralLinearGroup.det κ'.1) * t.seam.σ₀ (xiPt A i hi β β' p p₁' w) =
      ((((St (i + 1) hi).K β').lev.chi κ' : ℂˣ) : ℂ) * t.seam.σ₀ (xiPt A i hi β β' p p' w)) := by sorry
