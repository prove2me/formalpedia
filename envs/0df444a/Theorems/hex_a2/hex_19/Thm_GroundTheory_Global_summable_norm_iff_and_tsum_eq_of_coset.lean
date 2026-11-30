-- Prove2me | Theorems.hex_a2.hex_19.Thm_GroundTheory_Global_summable_norm_iff_and_tsum_eq_of_coset
-- name    : GroundTheory.Global.summable_norm_iff_and_tsum_eq_of_coset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:48:26.123756+00:00
-- url     : https://prove2.me/theorems/a2198db5-38bd-4f46-a876-88c4040edd64
-- title:
--   Global: summable norm iff and tsum eq of coset
-- statement:
--   The Global construction uses the summable norm iff and tsum eq of coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L104-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L104-L136

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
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
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.summable_norm_iff_and_tsum_eq_of_coset (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : K)
    (g : mixedSpace K → ℂ) (f : K → ℂ)
    (hf : ∀ ξ, f ξ = if ξ - c ∈ (J : FractionalIdeal (𝓞 K)⁰ K) then g (mixedEmbedding K ξ) else 0) :
    (Summable (fun ξ ↦ ‖f ξ‖) ↔
      Summable (fun α : idealLattice K J ↦ ‖g (α + mixedEmbedding K c)‖)) ∧
      ∑' ξ, f ξ = ∑' α : idealLattice K J, g (α + mixedEmbedding K c) := by sorry
