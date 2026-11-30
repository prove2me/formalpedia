-- Prove2me | Theorems.hex_a9.hex_c9.Thm_GroundTheory_Global_tendstoUniformlyOn_tsum_smul_algebraMap
-- name    : GroundTheory.Global.tendstoUniformlyOn_tsum_smul_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:11.828416+00:00
-- url     : https://prove2.me/theorems/a9c97ec1-5898-53ec-889a-87700109876b
-- title:
--   Global: tendsto Uniformly On tsum smul algebra Map
-- statement:
--   The Global construction uses the tendsto Uniformly On tsum smul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoissonUniform.lean#L196-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoissonUniform.lean#L196-L201

import Mathlib
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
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
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.tendstoUniformlyOn_tsum_smul_algebraMap {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    {C : Set (IdeleGroup K)} (hC : IsCompact C) :
    TendstoUniformlyOn (fun (s : Finset K) (a : IdeleGroup K) ↦ ∑ ξ ∈ s, F (a • algebraMap K 𝔸[K] ξ))
      (fun a ↦ ∑' ξ : K, F (a • algebraMap K 𝔸[K] ξ)) atTop C := by sorry
