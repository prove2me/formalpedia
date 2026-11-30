-- Prove2me | Theorems.hex_b9.hex_34.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_invSelf_pow
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_invSelf_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:20:54.585158+00:00
-- url     : https://prove2.me/theorems/b934ab37-ed9e-5976-8818-492705e68739
-- title:
--   Teich Lift: gauss Norm inv Self pow
-- statement:
--   The Teich Lift construction uses the gauss Norm inv Self pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L101-L106

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_invSelf_pow (c : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) :
    ConvergesAt (T.coeffB (IsLocalization.Away.invSelf T.π ^ c)) ρ ∧
      gaussNorm (T.coeffB (IsLocalization.Away.invSelf T.π ^ c)) ρ = ρ ^ (-(c : ℤ)) := by sorry
