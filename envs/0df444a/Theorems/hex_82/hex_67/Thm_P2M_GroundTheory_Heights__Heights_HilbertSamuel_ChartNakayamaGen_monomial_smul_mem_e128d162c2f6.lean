-- Prove2me | Theorems.hex_82.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_monomial_smul_mem_e128d162c2f6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_monomial_smul_mem_e128d162c2f6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:13:19.177321+00:00
-- url     : https://prove2.me/theorems/8267b82b-fe7d-5cc3-9a47-90fe5dc6dfe2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen monomial smul mem e128d162c2f6: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen monomial smul mem e128d162c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen monomial smul mem e128d162c2f6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen monomial smul mem e128d162c2f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L74-L76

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_monomial_smul_mem_e128d162c2f6 (h𝓜 : KH.IsMGraded S ι 𝓜) {e : K → ℤ} {m : M} (hm : m ∈ 𝓜 e)
    (μ : (Σ k, ι k) →₀ ℕ) (r : S) : (monomial μ r : MRingOver S ι) • m ∈ 𝓜 (e + mdeg μ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«monomial_smul_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_monomial_smul_mem_e128d162c2f6
