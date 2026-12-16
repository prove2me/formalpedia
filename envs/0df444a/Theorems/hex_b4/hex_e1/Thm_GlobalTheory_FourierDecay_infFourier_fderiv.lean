-- Prove2me | Theorems.hex_b4.hex_e1.Thm_GlobalTheory_FourierDecay_infFourier_fderiv
-- name    : GlobalTheory.FourierDecay.infFourier_fderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:22:45.432982+00:00
-- url     : https://prove2.me/theorems/b4e185eb-05fc-58d6-852f-c6860eb12cab
-- title:
--   Fourier Decay: inf Fourier fderiv
-- statement:
--   The Fourier Decay construction uses the inf Fourier fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierTransformUniformRapidDecayFamily.lean#L52-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierTransformUniformRapidDecayFamily.lean#L52-L78

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierTransformUniformRapidDecayFamily
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
noncomputable section
open Real Complex
open scoped FourierTransform
open GlobalTheory GlobalTheory.FourierDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem GlobalTheory.FourierDecay.infFourier_fderiv {f : (Fin n → Cinf E) → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (v u : Fin n → Cinf E) :
    infFourier (fun y => fderiv ℝ f y v) u = (2 * π * I * (pairL u v : ℂ)) * infFourier f u := by sorry
