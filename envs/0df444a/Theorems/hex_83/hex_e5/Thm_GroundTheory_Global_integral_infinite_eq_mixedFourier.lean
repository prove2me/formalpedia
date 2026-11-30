-- Prove2me | Theorems.hex_83.hex_e5.Thm_GroundTheory_Global_integral_infinite_eq_mixedFourier
-- name    : GroundTheory.Global.integral_infinite_eq_mixedFourier
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:44:54.213618+00:00
-- url     : https://prove2.me/theorems/83e59c5a-ce4b-561b-bc4f-ad04fff3ca8c
-- title:
--   Global: integral infinite eq mixed Fourier
-- statement:
--   The Global construction uses the integral infinite eq mixed Fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L94-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L94-L105

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.integral_infinite_eq_mixedFourier (φ : 𝓢(mixedSpace K, ℂ)) (y : InfiniteAdeleRing K) :
    ∫ z, φ (homeomorphMixedSpace K z) *
        (𝐞 (-mixedTraceForm K (homeomorphMixedSpace K z) (homeomorphMixedSpace K y)) : ℂ)
        ∂infiniteAdeleMeasure K =
      mixedFourier K φ (homeomorphMixedSpace K y) := by sorry
