-- Prove2me | Theorems.hex_c3.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redSys_twist_fd6993fb0779
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_redSys_twist_fd6993fb0779
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:39.624466+00:00
-- url     : https://prove2.me/theorems/c30fed37-321a-4677-b29b-812434736209
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman red Sys twist fd6993fb0779: P2 M Ground Theory Heights  Heights Kleiman red Sys twist fd6993fb0779
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman red Sys twist fd6993fb0779 construction uses the P2 M Ground Theory Heights  Heights Kleiman red Sys twist fd6993fb0779 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrictionSystems.lean#L68-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrictionSystems.lean#L68-L98

import Mathlib
import Definitions.hex_e3.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionLocal
import Definitions.hex_19.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionPowers
import Definitions.hex_85.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {K' : Type w} [Field K']
  [Algebra k K'] {N : ℕ} {x : Fin (N + 1) → Ω} {y : Fin (N + 1) → K'}
variable (hsp : primeOf (S := k) x ≤ primeOf (S := k) y) (hxy : ∀ i, y i ≠ 0 → x i ≠ 0)
include hsp

theorem P2M_GroundTheory_Heights__Heights_Kleiman_redSys_twist_fd6993fb0779 {P Q : SubSystem k x Ω} {γ δ : Ω} (hP : RedGood hxy P γ)
    (hQ : RedGood hxy Q δ) :
    redSys hxy (P.twist Q) (γ * δ) = (redSys hxy P γ).twist (redSys hxy Q δ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«redSys_twist» := P2M_GroundTheory_Heights__Heights_Kleiman_redSys_twist_fd6993fb0779
