-- Prove2me | Theorems.hex_5b.hex_f2.Thm_GroundTheory_Global_tendsto_sub_one_mul_continuedDedekindZeta
-- name    : GroundTheory.Global.tendsto_sub_one_mul_continuedDedekindZeta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:29:01.193041+00:00
-- url     : https://prove2.me/theorems/5bf2e2a4-94c7-5e6b-ba96-538be3912630
-- title:
--   Global: tendsto sub one mul continued Dedekind Zeta
-- statement:
--   The Global construction uses the tendsto sub one mul continued Dedekind Zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L68-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L68-L80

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

theorem GroundTheory.Global.tendsto_sub_one_mul_continuedDedekindZeta :
    Tendsto (fun s ↦ (s - 1) * continuedDedekindZeta K s) (𝓝[≠] 1)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by sorry
