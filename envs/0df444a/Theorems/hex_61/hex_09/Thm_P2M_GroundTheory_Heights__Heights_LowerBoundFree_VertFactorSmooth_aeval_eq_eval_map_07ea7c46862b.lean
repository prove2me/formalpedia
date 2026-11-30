-- Prove2me | Theorems.hex_61.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_aeval_eq_eval_map_07ea7c46862b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_aeval_eq_eval_map_07ea7c46862b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:35:00.848159+00:00
-- url     : https://prove2.me/theorems/61091755-5f9b-5222-a58e-05e3a7ecee53
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth aeval eq eval map 07ea7c46862b: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth aeval eq eval map 07ea7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth aeval eq eval map 07ea7c46862b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth aeval eq eval map 07ea7c46862b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L17-L19

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_aeval_eq_eval_map_07ea7c46862b (z : (Σ k, ι k) → ℂ) (g : MRing ι) :
    aeval z g = eval z (map (Int.castRingHom ℂ) g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorSmooth».«aeval_eq_eval_map» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_aeval_eq_eval_map_07ea7c46862b
