-- Prove2me | Theorems.hex_b7.hex_7e.Thm_GroundTheory_Global_integrable_schwartz_comp
-- name    : GroundTheory.Global.integrable_schwartz_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:44:54.363141+00:00
-- url     : https://prove2.me/theorems/b77ecc07-7f1f-5700-95a1-b4f4154f4244
-- title:
--   Global: integrable schwartz comp
-- statement:
--   The Global construction uses the integrable schwartz comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L42-L45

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

theorem GroundTheory.Global.integrable_schwartz_comp (φ : 𝓢(mixedSpace K, ℂ)) :
    Integrable (fun z ↦ φ (homeomorphMixedSpace K z)) (infiniteAdeleMeasure K) := by sorry
