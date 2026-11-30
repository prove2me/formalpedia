-- Prove2me | Theorems.hex_bf.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_eval_eq_zero_of_homog_c886919fcf95
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_eval_eq_zero_of_homog_c886919fcf95
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:51.665123+00:00
-- url     : https://prove2.me/theorems/bf7da0f5-21fd-5493-bb1f-f5b41a695185
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives eval eq zero of homog c886919fcf95: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives eval eq zero of ho
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives eval eq zero of homog c886919fcf95 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives eval eq zero of homog c886919fcf95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRepresentatives.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRepresentatives.lean#L47-L52

import Mathlib
import Definitions.hex_d5.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreRepresentatives
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreRepresentatives
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_eval_eq_zero_of_homog_c886919fcf95 {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ)
    (hz : ∀ f ∈ mCoordIdeal y, (∃ a, IsMultiHomog f a) → eval z (map (Int.castRingHom ℂ) f) = 0)
    (f : MRing ι) (hf : f ∈ mCoordIdeal y) : eval z (map (Int.castRingHom ℂ) f) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreRepresentatives».«eval_eq_zero_of_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_eval_eq_zero_of_homog_c886919fcf95
