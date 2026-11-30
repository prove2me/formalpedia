-- Prove2me | Theorems.hex_c4.hex_20.Thm_GroundTheory_Global_continuous_placeZetaBound
-- name    : GroundTheory.Global.continuous_placeZetaBound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:44:44.114776+00:00
-- url     : https://prove2.me/theorems/c42005ec-11a6-52f6-8f93-14b80d44f7ce
-- title:
--   Global: continuous place Zeta Bound
-- statement:
--   The Global construction uses the continuous place Zeta Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L76-L79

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
variable {K : Type*} [Field K]

theorem GroundTheory.Global.continuous_placeZetaBound (w : InfinitePlace K) {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    Continuous fun z : w.Completion ↦ ‖z‖ ^ ((w.mult : ℝ) * σ) / (1 + ‖z‖) ^ k := by sorry
