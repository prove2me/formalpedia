-- Prove2me | Theorems.hex_d8.hex_1c.Thm_GroundTheory_Global_exists_bound_schwartzBruhatTensor
-- name    : GroundTheory.Global.exists_bound_schwartzBruhatTensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:44:51.527209+00:00
-- url     : https://prove2.me/theorems/d81c7d8c-a949-55af-9414-0b3b65b7e76f
-- title:
--   Global: exists bound schwartz Bruhat Tensor
-- statement:
--   The Global construction uses the exists bound schwartz Bruhat Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L45-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L45-L93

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

theorem GroundTheory.Global.exists_bound_schwartzBruhatTensor (φ : 𝓢(mixedSpace K, ℂ))
    {g : FiniteAdeleRing (𝓞 K) K → ℂ} (hg : g ∈ finiteSchwartzBruhat K) (σ : ℝ) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ L : (FractionalIdeal (𝓞 K)⁰ K)ˣ, 0 ≤ C ∧ 2 * σ + 2 < k ∧
      ∀ x : IdeleGroup K, ‖schwartzBruhatTensor φ g (x : 𝔸[K])‖ * (ideleModule K x : ℝ) ^ σ ≤
        C * (infiniteZetaBound σ k (toInfinite K x) * finiteZetaBound L σ (toFinite K x)) := by sorry
