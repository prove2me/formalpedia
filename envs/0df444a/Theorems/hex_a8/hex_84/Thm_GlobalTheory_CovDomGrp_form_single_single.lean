-- Prove2me | Theorems.hex_a8.hex_84.Thm_GlobalTheory_CovDomGrp_form_single_single
-- name    : GlobalTheory.CovDomGrp.form_single_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:42:25.718506+00:00
-- url     : https://prove2.me/theorems/a8845092-aeed-5f70-ad68-f4e3596df9f6
-- title:
--   Cov Dom Grp: form single single
-- statement:
--   The Cov Dom Grp construction uses the form single single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHermitianIsometryMatrixIffMemIsometries.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHermitianIsometryMatrixIffMemIsometries.lean#L20-L22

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

theorem GlobalTheory.CovDomGrp.form_single_single {E : Type} [CommRing E] (σ : E →+* E) {m : ℕ} (M : Matrix (Fin m) (Fin m) E)
    (i j : Fin m) : GlobalTheory.SgAlg.form σ M (Pi.single j 1) (Pi.single i 1) = M i j := by sorry
