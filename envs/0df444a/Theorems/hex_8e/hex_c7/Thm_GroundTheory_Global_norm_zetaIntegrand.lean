-- Prove2me | Theorems.hex_8e.hex_c7.Thm_GroundTheory_Global_norm_zetaIntegrand
-- name    : GroundTheory.Global.norm_zetaIntegrand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:14:47.207606+00:00
-- url     : https://prove2.me/theorems/8ec7a063-98e0-4da5-bd3c-f9ff270cc091
-- title:
--   Global: norm zeta Integrand
-- statement:
--   The Global construction uses the norm zeta Integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L152-L156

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

theorem GroundTheory.Global.norm_zetaIntegrand (F : 𝔸[K] → ℂ) (χ : HeckeCharacter K) (s : ℂ) (x : IdeleGroup K) :
    ‖F x * (χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ s‖ =
      ‖F x‖ * (ideleModule K x : ℝ) ^ s.re := by sorry
