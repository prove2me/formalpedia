-- Prove2me | Theorems.hex_8e.hex_6f.Thm_GroundTheory_Global_summable_norm_adelicFourier_smul_algebraMap
-- name    : GroundTheory.Global.summable_norm_adelicFourier_smul_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:09.883338+00:00
-- url     : https://prove2.me/theorems/8e6f1dc6-3364-50ae-a555-882ae6a36132
-- title:
--   Global: summable norm adelic Fourier smul algebra Map
-- statement:
--   The Global construction uses the summable norm adelic Fourier smul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L296-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L296-L299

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

theorem GroundTheory.Global.summable_norm_adelicFourier_smul_algebraMap (a : IdeleGroup K) {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) :
    Summable fun ξ : K ↦ ‖adelicFourier K F (a⁻¹ • algebraMap K 𝔸[K] ξ)‖ := by sorry
