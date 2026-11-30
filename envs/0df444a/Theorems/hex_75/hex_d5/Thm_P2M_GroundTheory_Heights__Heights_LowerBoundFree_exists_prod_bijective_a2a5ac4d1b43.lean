-- Prove2me | Theorems.hex_75.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_prod_bijective_a2a5ac4d1b43
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_prod_bijective_a2a5ac4d1b43
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:41.386395+00:00
-- url     : https://prove2.me/theorems/75d58048-bee9-5972-8607-15e40ec36565
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free exists prod bijective a2a5ac4d1b43: P2 M Ground Theory Heights  Heights Lower Bound Free exists prod bijective a2a5ac4d1b43
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free exists prod bijective a2a5ac4d1b43 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free exists prod bijective a2a5ac4d1b43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PLevelSetLocalInj.lean#L78-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PLevelSetLocalInj.lean#L78-L111

import Mathlib
import Definitions.hex_72.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLevelSetLocalInj
import Definitions.hex_ec.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PLevelSetLocalInj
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
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_prod_bijective_a2a5ac4d1b43 {J R : Type} [Fintype J] [Fintype R] (L : (J → ℂ) →ₗ[ℂ] (R → ℂ))
    (hL : LinearMap.range L = ⊤) (m : ℕ) (hm : m + Fintype.card R = Fintype.card J) :
    ∃ π : (J → ℂ) →ₗ[ℂ] (Fin m → ℂ),
      LinearMap.ker (L.prod π) = ⊥ ∧ LinearMap.range (L.prod π) = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«exists_prod_bijective» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_prod_bijective_a2a5ac4d1b43
