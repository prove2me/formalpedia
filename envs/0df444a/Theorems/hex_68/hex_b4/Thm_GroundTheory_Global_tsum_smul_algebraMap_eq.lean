-- Prove2me | Theorems.hex_68.hex_b4.Thm_GroundTheory_Global_tsum_smul_algebraMap_eq
-- name    : GroundTheory.Global.tsum_smul_algebraMap_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:47:44.177334+00:00
-- url     : https://prove2.me/theorems/68b4f6a2-9da0-55ee-9e9a-5e2e62e4ff66
-- title:
--   Global: tsum smul algebra Map eq
-- statement:
--   The Global construction uses the tsum smul algebra Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L301-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L301-L307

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

theorem GroundTheory.Global.tsum_smul_algebraMap_eq (a : IdeleGroup K) {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K) :
    ∑' ξ : K, F (a • algebraMap K 𝔸[K] ξ) =
      ((IdeleGroup.ideleModule K a : ℝ)⁻¹ : ℂ) *
        ∑' ξ : K, adelicFourier K F (a⁻¹ • algebraMap K 𝔸[K] ξ) := by sorry
