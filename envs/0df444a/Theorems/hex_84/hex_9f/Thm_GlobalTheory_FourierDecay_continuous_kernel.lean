-- Prove2me | Theorems.hex_84.hex_9f.Thm_GlobalTheory_FourierDecay_continuous_kernel
-- name    : GlobalTheory.FourierDecay.continuous_kernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:23:29.440232+00:00
-- url     : https://prove2.me/theorems/849f0a34-10bc-5f75-b0b7-d89f52e3dda9
-- title:
--   Fourier Decay: continuous kernel
-- statement:
--   The Fourier Decay construction uses the continuous kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierTransformUniformRapidDecayFamily.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierTransformUniformRapidDecayFamily.lean#L49-L50

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierTransformUniformRapidDecayFamily
import Theorems.hex_ff.hex_a3.Thm_GlobalTheory_AutomorphicL2KernelContinuous_continuous_kernel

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

theorem GlobalTheory.FourierDecay.continuous_kernel (u : Fin n → Cinf E) : Continuous (fun y => (𝐞 (-pairL u y) : ℂ)) := by sorry
