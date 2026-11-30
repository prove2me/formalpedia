-- Prove2me | Theorems.hex_b4.hex_27.Thm_GroundTheory_Global_schwartzBruhatTensor_sum
-- name    : GroundTheory.Global.schwartzBruhatTensor_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:47:29.660179+00:00
-- url     : https://prove2.me/theorems/b427ec49-a247-5294-af65-e998015bd325
-- title:
--   Global: schwartz Bruhat Tensor sum
-- statement:
--   The Global construction uses the schwartz Bruhat Tensor sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L200-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L200-L205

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

theorem GroundTheory.Global.schwartzBruhatTensor_sum (φ : 𝓢(mixedSpace K, ℂ)) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (g : ι → 𝔸ᶠ[K] → ℂ) :
    schwartzBruhatTensor φ (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i • schwartzBruhatTensor φ (g i) := by sorry
