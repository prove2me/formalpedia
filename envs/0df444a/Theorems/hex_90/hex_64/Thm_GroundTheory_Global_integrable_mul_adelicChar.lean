-- Prove2me | Theorems.hex_90.hex_64.Thm_GroundTheory_Global_integrable_mul_adelicChar
-- name    : GroundTheory.Global.integrable_mul_adelicChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:44:59.998391+00:00
-- url     : https://prove2.me/theorems/9064e0cd-e82b-5fa3-8c40-a657a6eb8e1a
-- title:
--   Global: integrable mul adelic Char
-- statement:
--   The Global construction uses the integrable mul adelic Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L71-L75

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

theorem GroundTheory.Global.integrable_mul_adelicChar {F : 𝔸[K] → ℂ} (hF : Integrable F (adeleMeasure K))
    (y : 𝔸[K]) :
    Integrable (fun x ↦ F x * (adelicChar K (x * y) : ℂ)) (adeleMeasure K) := by sorry
