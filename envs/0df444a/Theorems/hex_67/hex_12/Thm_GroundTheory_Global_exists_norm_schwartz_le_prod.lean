-- Prove2me | Theorems.hex_67.hex_12.Thm_GroundTheory_Global_exists_norm_schwartz_le_prod
-- name    : GroundTheory.Global.exists_norm_schwartz_le_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:52:29.033514+00:00
-- url     : https://prove2.me/theorems/6712a68a-543a-5533-869e-c4c4fd8a460d
-- title:
--   Global: exists norm schwartz le prod
-- statement:
--   The Global construction uses the exists norm schwartz le prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L150-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L150-L170

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
open GroundTheory GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.exists_norm_schwartz_le_prod (φ : 𝓢(mixedSpace K, ℂ)) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : InfiniteAdeleRing K,
      ‖φ (homeomorphMixedSpace K x)‖ ≤ C * ∏ w, ((1 + ‖x w‖) ^ k)⁻¹ := by sorry
