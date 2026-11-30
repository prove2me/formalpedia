-- Prove2me | Theorems.hex_9a.hex_13.Thm_GroundTheory_Global_adelicChar_mul_eq
-- name    : GroundTheory.Global.adelicChar_mul_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:40:20.601313+00:00
-- url     : https://prove2.me/theorems/9a13e027-fe69-5d97-bdd5-3504aac604fd
-- title:
--   Global: adelic Char mul eq
-- statement:
--   The Global construction uses the adelic Char mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L19-L27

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

theorem GroundTheory.Global.adelicChar_mul_eq (x y : 𝔸[K]) :
    (adelicChar K (x * y) : ℂ) =
      (𝐞 (-mixedTraceForm K (homeomorphMixedSpace K x.1) (homeomorphMixedSpace K y.1)) : ℂ) *
        (finiteAdelicChar K (x.2 * y.2) : ℂ) := by sorry
