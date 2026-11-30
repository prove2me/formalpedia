-- Prove2me | Theorems.hex_49.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_mdeg_of_mem_support_comp_bd9937fbb87e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_mdeg_of_mem_support_comp_bd9937fbb87e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:18:16.023033+00:00
-- url     : https://prove2.me/theorems/49535613-1106-5907-80a5-6de5b3e61198
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen mdeg of mem support comp bd9937fbb87e: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen mdeg of mem support c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen mdeg of mem support comp bd9937fbb87e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen mdeg of mem support comp bd9937fbb87e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L24-L29

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_mdeg_of_mem_support_comp_bd9937fbb87e {g : K → ℤ} {b : MRingOver S ι} {μ : (Σ k, ι k) →₀ ℕ}
    (hμ : μ ∈ (comp g b).support) : mdeg μ = g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«mdeg_of_mem_support_comp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_mdeg_of_mem_support_comp_bd9937fbb87e
