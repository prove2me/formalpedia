-- Prove2me | Theorems.hex_c6.hex_39.Thm_GroundTheory_PAdicHodge_ACris_theta_mem_range_of_phi_eq
-- name    : GroundTheory.PAdicHodge.ACris.theta_mem_range_of_phi_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:07:14.562952+00:00
-- url     : https://prove2.me/theorems/c6398b1a-2e96-543b-8f84-5c3a209a534f
-- title:
--   ACris: theta mem range of phi eq
-- statement:
--   The ACris construction uses the theta mem range of phi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqFixed.lean#L224-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqFixed.lean#L224-L253

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.theta_mem_range_of_phi_eq {y : ACris ℂ_[p] p} (hy : phi ℂ_[p] p y = y) :
    ∃ q : ℚ_[p], ((theta ℂ_[p] p y : 𝒪) : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] q := by sorry
