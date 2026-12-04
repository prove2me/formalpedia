-- Prove2me | Theorems.hex_56.hex_1c.Thm_GroundTheory_Global_differentiableOn_continuedDedekindZeta
-- name    : GroundTheory.Global.differentiableOn_continuedDedekindZeta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:29:03.547827+00:00
-- url     : https://prove2.me/theorems/561c6023-689e-56ca-8bbf-aa9eb8b44dfb
-- title:
--   Global: differentiable On continued Dedekind Zeta
-- statement:
--   The Global construction uses the differentiable On continued Dedekind Zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L52-L62

import Mathlib
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open HeckeCharacter

theorem GroundTheory.Global.differentiableOn_continuedDedekindZeta :
    DifferentiableOn ℂ (continuedDedekindZeta K) {1}ᶜ := by sorry
