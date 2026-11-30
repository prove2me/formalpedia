-- Prove2me | Theorems.hex_ae.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_eq_zero_of_mem_1e4ccd659885
-- name    : P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_eq_zero_of_mem_1e4ccd659885
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:29:40.406556+00:00
-- url     : https://prove2.me/theorems/ae13674e-6c3a-5686-8928-bbca0e924c6b
-- title:
--   P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval eq zero of mem 1e4ccd659885: P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval eq zero of mem 1e4ccd659885
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval eq zero of mem 1e4ccd659885 construction uses the P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval eq zero of mem 1e4ccd659885 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AevalNeZeroOfNotMem.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AevalNeZeroOfNotMem.lean#L28-L30

import Mathlib
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsMoreRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_21.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AevalNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.ChartFiniteness
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')}
omit [Fintype K] [∀ k, Fintype (ι k)] [Fintype K'] [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_eq_zero_of_mem_1e4ccd659885 (G : GenFibre v P') {f : MRing ι'} (hf : f ∈ P') : aeval G.x' f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«ChartFiniteness».«aeval_eq_zero_of_mem» := P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_eq_zero_of_mem_1e4ccd659885
