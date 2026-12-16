-- Prove2me | Theorems.hex_56.hex_10.Thm_GlobalTheory_SchwartzBruhatMoments_aestronglyMeasurable_weight
-- name    : GlobalTheory.SchwartzBruhatMoments.aestronglyMeasurable_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:31:34.803573+00:00
-- url     : https://prove2.me/theorems/5610c93b-2f3c-5ee6-ac24-df0e0f06d7fb
-- title:
--   Schwartz Bruhat Moments: aestrongly Measurable weight
-- statement:
--   The Schwartz Bruhat Moments construction uses the aestrongly Measurable weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchwartzBruhatIntegrableMoments.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchwartzBruhatIntegrableMoments.lean#L55-L66

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddPowLe
import Definitions.hex_5e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMoments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GroundTheory.Automorphic.GJMatrix GlobalTheory.ThetaPoisson
open scoped Classical
open GlobalTheory GlobalTheory.SchwartzBruhatMoments
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}

theorem GlobalTheory.SchwartzBruhatMoments.aestronglyMeasurable_weight (k : ℕ) :
    AEStronglyMeasurable (fun x : Fin m → Ad E => (1 + ‖fun i => pInf E (x i)‖) ^ k)
      (adeleMeasurePi E) := by sorry
