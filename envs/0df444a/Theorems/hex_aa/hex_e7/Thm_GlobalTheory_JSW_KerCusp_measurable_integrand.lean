-- Prove2me | Theorems.hex_aa.hex_e7.Thm_GlobalTheory_JSW_KerCusp_measurable_integrand
-- name    : GlobalTheory.JSW.KerCusp.measurable_integrand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T17:49:53.974979+00:00
-- url     : https://prove2.me/theorems/aae7957d-0444-512d-af49-83eed6ba6ee9
-- title:
--   Ker Cusp: measurable integrand
-- statement:
--   The Ker Cusp construction uses the measurable integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalArchimedeanKernelConvolutionOperator.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalArchimedeanKernelConvolutionOperator.lean#L23-L44

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalArchimedeanKernelConvolutionOperator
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
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KerCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.KerCusp.measurable_integrand {r : ℕ} [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)]
    {X : Type} [MeasurableSpace X] {k : X → ℂ} {γ : X → GL (Fin a) (Cinf E)} (hk : Measurable k)
    (hγ : Measurable (fun x => (γ x : Matrix (Fin a) (Fin a) (Cinf E)))) (φ : Sm E a)
    (hc : Continuous φ.1) (g : GA E a) :
    Measurable (Function.uncurry fun (u : BlockIx a r → Ad E) (x : X) => k x * φ.1 (unip u * g * infGL E a (γ x))) := by sorry
