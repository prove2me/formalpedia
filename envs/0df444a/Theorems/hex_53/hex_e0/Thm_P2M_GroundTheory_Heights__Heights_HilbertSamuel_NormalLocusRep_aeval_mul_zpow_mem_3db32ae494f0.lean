-- Prove2me | Theorems.hex_53.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_aeval_mul_zpow_mem_3db32ae494f0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_aeval_mul_zpow_mem_3db32ae494f0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:50:51.620852+00:00
-- url     : https://prove2.me/theorems/53e0ae72-ab2a-4a18-8825-7f643d2bd4c7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep aeval mul zpow mem 3db32ae494f0: P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep aeval mul zpow mem 3db32ae494f0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep aeval mul zpow mem 3db32ae494f0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep aeval mul zpow mem 3db32ae494f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNormalLocusRep.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNormalLocusRep.lean#L19-L22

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_aeval_mul_zpow_mem_3db32ae494f0 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {d : K → ℕ} {g : MRing ι}
    (hg : IsMultiHomog g d) : aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-(d k : ℤ)) ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormalLocusRep».«aeval_mul_zpow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_aeval_mul_zpow_mem_3db32ae494f0
