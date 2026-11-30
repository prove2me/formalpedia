-- Prove2me | Theorems.hex_cf.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_smul_mem_1060817b29c7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_smul_mem_1060817b29c7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:20:24.192904+00:00
-- url     : https://prove2.me/theorems/cfd3e8cd-97b3-53ff-80a7-83de1707bc23
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp smul mem 1060817b29c7: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp smul mem 1060817b29c7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp smul mem 1060817b29c7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp smul mem 1060817b29c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L78-L84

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
variable {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {𝓜 : (K → ℤ) → Submodule S M}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_smul_mem_1060817b29c7 (h𝓜 : KH.IsMGraded S ι 𝓜) {e g : K → ℤ} {m : M} (hm : m ∈ 𝓜 e)
    (b : MRingOver S ι) : comp g b • m ∈ 𝓜 (e + g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«comp_smul_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_smul_mem_1060817b29c7
