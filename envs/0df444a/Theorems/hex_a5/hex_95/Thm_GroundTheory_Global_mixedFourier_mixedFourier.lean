-- Prove2me | Theorems.hex_a5.hex_95.Thm_GroundTheory_Global_mixedFourier_mixedFourier
-- name    : GroundTheory.Global.mixedFourier_mixedFourier
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:50:55.734801+00:00
-- url     : https://prove2.me/theorems/a5950059-b3da-50b0-84a1-5517d9184e69
-- title:
--   Global: mixed Fourier mixed Fourier
-- statement:
--   The Global construction uses the mixed Fourier mixed Fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L143-L145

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

theorem GroundTheory.Global.mixedFourier_mixedFourier (φ : 𝓢(mixedSpace K, ℂ)) (m : mixedSpace K) :
    mixedFourier K (mixedFourier K φ) m = φ (-m) := by sorry
