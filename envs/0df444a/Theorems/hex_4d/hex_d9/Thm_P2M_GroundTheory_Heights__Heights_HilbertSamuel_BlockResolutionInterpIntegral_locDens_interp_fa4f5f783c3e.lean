-- Prove2me | Theorems.hex_4d.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionInterpIntegral_locDens_interp_fa4f5f783c3e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionInterpIntegral_locDens_interp_fa4f5f783c3e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:09.31897+00:00
-- url     : https://prove2.me/theorems/4dd941b1-6bce-5550-ad7b-c680e5ae51aa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Interp Integral loc Dens interp fa4f5f783c3e: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Interp Integral lo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Interp Integral loc Dens interp fa4f5f783c3e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Interp Integral loc Dens interp fa4f5f783c3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionInterpIntegral.lean#L20-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionInterpIntegral.lean#L20-L78

import Mathlib
import Definitions.hex_3e.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionInterpIntegral
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_9a.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionInterpIntegral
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionInterpIntegral
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionInterpIntegral_locDens_interp_fa4f5f783c3e (d : HSMBlockDatum D K ι Ω) {A' : HermLine ι} (hA' : IsSmoothHerm A')
    (t : ℝ) (j : Fin d.R.A.n) {y : Fin D → ℂ} (hy : y ∈ (d.R.A.chart j).target) :
    locDens d.R.A (fun _ => blockInterpPot d d.A A' t) j y =
      ∑ i ∈ Finset.range (D + 1), (D.choose i : ℝ) * t ^ i * (1 - t) ^ (D - i) *
        locDens d.R.A (fun k : Fin D => if k.val < i then AnResBridge.potOf d.R A'
          else AnResBridge.potOf d.R d.A) j y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionInterpIntegral».«locDens_interp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionInterpIntegral_locDens_interp_fa4f5f783c3e
