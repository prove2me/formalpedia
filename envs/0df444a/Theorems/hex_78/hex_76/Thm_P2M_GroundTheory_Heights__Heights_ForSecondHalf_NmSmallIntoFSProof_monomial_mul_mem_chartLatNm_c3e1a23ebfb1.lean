-- Prove2me | Theorems.hex_78.hex_76.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_monomial_mul_mem_chartLatNm_c3e1a23ebfb1
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_monomial_mul_mem_chartLatNm_c3e1a23ebfb1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:21.729777+00:00
-- url     : https://prove2.me/theorems/78765bc3-170a-5ab8-850d-5c408146d2a3
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof monomial mul mem chart Lat Nm c3e1a23ebfb1: P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof monomial
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof monomial mul mem chart Lat Nm c3e1a23ebfb1 construction uses the P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof monomial mul mem chart Lat Nm c3e1a23ebfb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L56-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L56-L78

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_monomial_mul_mem_chartLatNm_c3e1a23ebfb1 (y : (Σ k, ι k) → Ω) (a : K → ℤ) (M : ℕ) (e : K → ℕ)
    (he : ∀ k, (e k : ℤ) = M - a k) (i₀ : ∀ k, ι k) (τ : ℕ) {s : Ω} (hs : s ∈ chartLatNm y a τ) :
    aeval y (chartMon i₀ e) ^ τ * s ∈ chartLatNm y (fun _ => (M : ℤ)) τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«NmSmallIntoFSProof».«monomial_mul_mem_chartLatNm» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_monomial_mul_mem_chartLatNm_c3e1a23ebfb1
