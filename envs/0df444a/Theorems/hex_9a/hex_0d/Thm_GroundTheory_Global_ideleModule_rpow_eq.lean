-- Prove2me | Theorems.hex_9a.hex_0d.Thm_GroundTheory_Global_ideleModule_rpow_eq
-- name    : GroundTheory.Global.ideleModule_rpow_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:54:24.668363+00:00
-- url     : https://prove2.me/theorems/9a0d0d15-aa0a-4c39-8937-6eee458d13ae
-- title:
--   Global: idele Module rpow eq
-- statement:
--   The Global construction uses the idele Module rpow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L35-L43

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding Metric
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.ideleModule_rpow_eq (x : IdeleGroup K) (σ : ℝ) :
    (ideleModule K x : ℝ) ^ σ = (∏ w, ‖((toInfinite K x : (InfiniteAdeleRing K)ˣ) :
      InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ)) * finiteModule (ofFinite (toFinite K x)) ^ σ := by sorry
