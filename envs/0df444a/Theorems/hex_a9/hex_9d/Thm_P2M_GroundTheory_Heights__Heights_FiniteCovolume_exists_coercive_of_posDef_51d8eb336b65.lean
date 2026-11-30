-- Prove2me | Theorems.hex_a9.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_coercive_of_posDef_51d8eb336b65
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_coercive_of_posDef_51d8eb336b65
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T03:39:51.444716+00:00
-- url     : https://prove2.me/theorems/a99dcf95-105f-49a1-ae84-fae787bdfb16
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume exists coercive of pos Def 51d8eb336b65: P2 M Ground Theory Heights  Heights Finite Covolume exists coercive of pos Def 51d8eb336b65
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume exists coercive of pos Def 51d8eb336b65 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume exists coercive of pos Def 51d8eb336b65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLatticePointsBelowFinite.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLatticePointsBelowFinite.lean#L12-L14

import Mathlib
import Definitions.hex_c8.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Imports
import Definitions.hex_1e.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoerciveOfPositiveDefinite
import Definitions.hex_f1.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLatticePointsBelowFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix
open scoped ComplexOrder
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_coercive_of_posDef_51d8eb336b65 {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ} (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ (z : ι → ℂ) (j : ι), c * ‖z j‖ ^ 2 ≤ (star z ⬝ᵥ (P *ᵥ z)).re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«exists_coercive_of_posDef» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_coercive_of_posDef_51d8eb336b65
