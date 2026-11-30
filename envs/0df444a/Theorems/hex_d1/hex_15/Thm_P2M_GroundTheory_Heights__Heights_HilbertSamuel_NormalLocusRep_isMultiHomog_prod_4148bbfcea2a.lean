-- Prove2me | Theorems.hex_d1.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_isMultiHomog_prod_4148bbfcea2a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_isMultiHomog_prod_4148bbfcea2a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:51.645134+00:00
-- url     : https://prove2.me/theorems/d115f21a-39c3-5539-abfb-40a4cffdad2b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep is Multi Homog prod 4148bbfcea2a: P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep is Multi Homog prod 4148bbfcea
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep is Multi Homog prod 4148bbfcea2a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep is Multi Homog prod 4148bbfcea2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNormalLocusRep.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNormalLocusRep.lean#L96-L104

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_isMultiHomog_prod_4148bbfcea2a {J : Type} (s : Finset J) (H : J → MRing ι) (N : J → K → ℕ)
    (hH : ∀ j ∈ s, IsMultiHomog (H j) (N j)) : IsMultiHomog (∏ j ∈ s, H j) (∑ j ∈ s, N j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormalLocusRep».«isMultiHomog_prod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_isMultiHomog_prod_4148bbfcea2a
