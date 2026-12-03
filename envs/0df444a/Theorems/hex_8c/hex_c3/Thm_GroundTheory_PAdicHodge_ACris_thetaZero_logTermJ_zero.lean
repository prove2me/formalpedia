-- Prove2me | Theorems.hex_8c.hex_c3.Thm_GroundTheory_PAdicHodge_ACris_thetaZero_logTermJ_zero
-- name    : GroundTheory.PAdicHodge.ACris.thetaZero_logTermJ_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:16:03.307165+00:00
-- url     : https://prove2.me/theorems/8cc39aee-f09b-4f18-86fa-6bc27ec961c4
-- title:
--   ACris: theta Zero log Term J zero
-- statement:
--   The ACris construction uses the theta Zero log Term J zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L222-L226

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}

theorem GroundTheory.PAdicHodge.ACris.thetaZero_logTermJ_zero {x : AInf K p} (hx : x ∈ pdIdeal K p) :
    thetaZero K p (logTermJ hx 0) = θ x := by sorry
