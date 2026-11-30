-- Prove2me | Theorems.hex_6a.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_rename_eq_b6ecd52f1c48
-- name    : P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_rename_eq_b6ecd52f1c48
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:29:39.434767+00:00
-- url     : https://prove2.me/theorems/6af162c6-046f-5fc5-b6e7-8579a33955ac
-- title:
--   P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval rename eq b6ecd52f1c48: P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval rename eq b6ecd52f1c48
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval rename eq b6ecd52f1c48 construction uses the P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval rename eq b6ecd52f1c48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AevalNeZeroOfNotMem.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AevalNeZeroOfNotMem.lean#L20-L24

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

theorem P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_rename_eq_b6ecd52f1c48 (G : GenFibre v P') (A : MRing ι) :
    aeval G.x' (rename v A) = algebraMap G.Φ G.Φ' (aeval G.x A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«ChartFiniteness».«aeval_rename_eq» := P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_rename_eq_b6ecd52f1c48
