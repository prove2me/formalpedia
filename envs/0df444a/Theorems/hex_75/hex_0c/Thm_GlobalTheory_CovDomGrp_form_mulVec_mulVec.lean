-- Prove2me | Theorems.hex_75.hex_0c.Thm_GlobalTheory_CovDomGrp_form_mulVec_mulVec
-- name    : GlobalTheory.CovDomGrp.form_mulVec_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:42:36.916487+00:00
-- url     : https://prove2.me/theorems/750cfcb6-18f2-5867-a53e-3967248cf369
-- title:
--   Cov Dom Grp: form mul Vec mul Vec
-- statement:
--   The Cov Dom Grp construction uses the form mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHermitianIsometryMatrixIffMemIsometries.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHermitianIsometryMatrixIffMemIsometries.lean#L11-L18

import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermitianIsometryMatrixIffMemIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovDomGrp

theorem GlobalTheory.CovDomGrp.form_mulVec_mulVec {E : Type} [CommRing E] (σ : E →+* E) {m : ℕ} (J γ : Matrix (Fin m) (Fin m) E)
    (x y : Fin m → E) :
    GlobalTheory.SgAlg.form σ J (γ *ᵥ x) (γ *ᵥ y) = GlobalTheory.SgAlg.form σ (GlobalTheory.SgAlg.cT σ γ * J * γ) x y := by sorry
