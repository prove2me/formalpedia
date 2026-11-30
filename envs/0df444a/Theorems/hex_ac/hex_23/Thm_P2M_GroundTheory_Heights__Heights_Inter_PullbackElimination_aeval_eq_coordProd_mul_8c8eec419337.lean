-- Prove2me | Theorems.hex_ac.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_aeval_eq_coordProd_mul_8c8eec419337
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_aeval_eq_coordProd_mul_8c8eec419337
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:20.91814+00:00
-- url     : https://prove2.me/theorems/ac2366a5-1877-5ebd-afab-6290f7802f74
-- title:
--   P2 M Ground Theory Heights  Heights Inter Pullback Elimination aeval eq coord Prod mul 8c8eec419337: P2 M Ground Theory Heights  Heights Inter Pullback Elimination aeval eq coord Prod mul 8c8eec419337
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Pullback Elimination aeval eq coord Prod mul 8c8eec419337 construction uses the P2 M Ground Theory Heights  Heights Inter Pullback Elimination aeval eq coord Prod mul 8c8eec419337 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L20-L41

import Mathlib
import Definitions.hex_34.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_7e.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PProjBundleMultiHomogGrad
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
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
open GroundTheory.Heights₂.Heights.Inter.PullbackElimination
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_aeval_eq_coordProd_mul_8c8eec419337 {F : Type} [Field F] [Algebra ℤ F] {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d)
    (c : ∀ k, ι k) (y : (Σ k, ι k) → F) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    aeval y g = (∏ k, y ⟨k, c k⟩ ^ d k) * aeval (fun p => y p / y ⟨p.1, c p.1⟩) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PullbackElimination».«aeval_eq_coordProd_mul» := P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_aeval_eq_coordProd_mul_8c8eec419337
