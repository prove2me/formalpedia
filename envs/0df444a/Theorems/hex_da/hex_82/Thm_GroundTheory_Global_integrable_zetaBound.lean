-- Prove2me | Theorems.hex_da.hex_82.Thm_GroundTheory_Global_integrable_zetaBound
-- name    : GroundTheory.Global.integrable_zetaBound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:53:14.942293+00:00
-- url     : https://prove2.me/theorems/da8200cb-be93-53b1-97c0-0804ea182cb6
-- title:
--   Global: integrable zeta Bound
-- statement:
--   The Global construction uses the integrable zeta Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L95-L103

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

theorem GroundTheory.Global.integrable_zetaBound {σ : ℝ} (hσ : 1 < σ) {k : ℕ} (hk : 2 * σ + 2 < k)
    (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Integrable (fun x : IdeleGroup K ↦
      infiniteZetaBound σ k (toInfinite K x) * finiteZetaBound L σ (toFinite K x))
      (ideleMeasure K) := by sorry
