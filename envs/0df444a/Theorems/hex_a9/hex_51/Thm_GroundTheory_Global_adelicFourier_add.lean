-- Prove2me | Theorems.hex_a9.hex_51.Thm_GroundTheory_Global_adelicFourier_add
-- name    : GroundTheory.Global.adelicFourier_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:18:47.434455+00:00
-- url     : https://prove2.me/theorems/a9510ae0-2f4f-48dc-97d1-04cb2950ad9d
-- title:
--   Global: adelic Fourier add
-- statement:
--   The Global construction uses the adelic Fourier add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L77-L82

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

theorem GroundTheory.Global.adelicFourier_add {F G : 𝔸[K] → ℂ} (hF : Integrable F (adeleMeasure K))
    (hG : Integrable G (adeleMeasure K)) :
    adelicFourier K (F + G) = adelicFourier K F + adelicFourier K G := by sorry
