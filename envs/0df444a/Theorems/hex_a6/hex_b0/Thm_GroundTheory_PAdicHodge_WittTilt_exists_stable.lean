-- Prove2me | Theorems.hex_a6.hex_b0.Thm_GroundTheory_PAdicHodge_WittTilt_exists_stable
-- name    : GroundTheory.PAdicHodge.WittTilt.exists_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:01:20.917064+00:00
-- url     : https://prove2.me/theorems/a6b0c261-d701-55d7-a89c-470d21c07f74
-- title:
--   Witt Tilt: exists stable
-- statement:
--   The Witt Tilt construction uses the exists stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonApprox.lean#L204-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonApprox.lean#L204-L258

import Mathlib
import Definitions.hex_07.hex_fe.Def_GroundTheory_PAdicHodge_BCrisNewtonNorm
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector Laurent ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "θ" => fontaineTheta (normInteger K) p
variable {ρ : ℝ}
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WittTilt.exists_stable {a : ACris K p} (ha : a ≠ 0) :
    ∃ (ρ₂ : ℝ) (N₀ : ℕ) (c₀ : ACrisZero K p), ‖(p : K)‖ < ρ₂ ∧ ρ₂ < 1 ∧
      a - algebraMap _ (ACris K p) c₀ ∈ Ideal.span {(p : ACris K p) ^ N₀} ∧
      (∀ ρ ∈ Set.Icc ‖(p : K)‖ ρ₂, ρ ^ N₀ < gn K p ρ (c₀ : 𝔸)) ∧
      ∀ N ≥ N₀, ∀ c : ACrisZero K p,
        a - algebraMap _ (ACris K p) c ∈ Ideal.span {(p : ACris K p) ^ N} →
          ∀ ρ ∈ Set.Icc ‖(p : K)‖ ρ₂, gn K p ρ (c : 𝔸) = gn K p ρ (c₀ : 𝔸) := by sorry
