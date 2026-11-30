-- Prove2me | Theorems.hex_d2.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_exists_conductor_4e05b766085b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_exists_conductor_4e05b766085b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:48:29.258132+00:00
-- url     : https://prove2.me/theorems/d27afda5-2641-5fea-8d19-1208680a0be2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep exists conductor 4e05b766085b: P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep exists conductor 4e05b766085b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep exists conductor 4e05b766085b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep exists conductor 4e05b766085b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNormalLocusRep.lean#L55-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNormalLocusRep.lean#L55-L92

import Mathlib
import Definitions.hex_95.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormalLocusRep
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_FiniteIntegralClosureCharZero
import Definitions.hex_58.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNormalLocusRep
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormalLocusRep
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_exists_conductor_4e05b766085b [CharZero Ω] (y : (Σ k, ι k) → Ω) (hbir : Birational y) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∃ a ∈ chartRingZ y c, a ≠ 0 ∧ ∀ t ∈ integralClosure (chartRingZ y c) Ω, a * t ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormalLocusRep».«exists_conductor» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_exists_conductor_4e05b766085b
