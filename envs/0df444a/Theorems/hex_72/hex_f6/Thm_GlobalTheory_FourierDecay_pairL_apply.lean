-- Prove2me | Theorems.hex_72.hex_f6.Thm_GlobalTheory_FourierDecay_pairL_apply
-- name    : GlobalTheory.FourierDecay.pairL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:23:03.682934+00:00
-- url     : https://prove2.me/theorems/72f62c3f-d343-5f15-81d7-bb2b5e80dab6
-- title:
--   Fourier Decay: pair L apply
-- statement:
--   The Fourier Decay construction uses the pair L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierTransformUniformRapidDecayFamily.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierTransformUniformRapidDecayFamily.lean#L25-L25

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierTransformUniformRapidDecayFamily
import Theorems.hex_76.hex_e7.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_pairL_apply
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem GlobalTheory.FourierDecay.pairL_apply (u x : Fin n → Cinf E) : pairL u x = ∑ i, ∑ w, 2 * (x i w * u i w).re := by sorry
