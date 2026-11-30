-- Prove2me | Theorems.hex_52.hex_4d.Thm_GroundTheory_Global_det_mulLeft_mixedSpace
-- name    : GroundTheory.Global.det_mulLeft_mixedSpace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T03:16:08.681015+00:00
-- url     : https://prove2.me/theorems/524d1e92-0f44-42e1-846b-18104c24b8cc
-- title:
--   Global: det mul Left mixed Space
-- statement:
--   The Global construction uses the det mul Left mixed Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdeleScaling.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdeleScaling.lean#L16-L28

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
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
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace IsDedekindDomain
  MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.det_mulLeft_mixedSpace (c : mixedSpace K) :
    LinearMap.det (LinearMap.mulLeft ℝ c) =
      (∏ w, c.1 w) * ∏ w, Complex.normSq (c.2 w) := by sorry
