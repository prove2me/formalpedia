-- Prove2me | Theorems.hex_a8.hex_a1.Thm_GlobalTheory_JSW_measurable_smooth_comp_infGL
-- name    : GlobalTheory.JSW.measurable_smooth_comp_infGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:13:04.453244+00:00
-- url     : https://prove2.me/theorems/a8a12c82-ff11-5aa3-ac5c-f2c2c80f1bd0
-- title:
--   JSW: measurable smooth comp inf GL
-- statement:
--   The JSW construction uses the measurable smooth comp inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KernelOperatorIntegrableContinuousSmooth.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KernelOperatorIntegrableContinuousSmooth.lean#L9-L26

import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_77.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelOperatorIntegrableContinuousSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.measurable_smooth_comp_infGL {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
    {X : Type} [MeasurableSpace X] (γ : X → GL (Fin a) (Cinf E))
    (hγ : Measurable (fun x => (γ x : Matrix (Fin a) (Fin a) (Cinf E)))) (φ : Sm E a) (g : GA E a) :
    Measurable (fun x => φ.1 (g * infGL E a (γ x))) := by sorry
