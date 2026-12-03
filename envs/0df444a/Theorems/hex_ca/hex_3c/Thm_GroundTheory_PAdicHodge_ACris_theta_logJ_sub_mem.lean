-- Prove2me | Theorems.hex_ca.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_theta_logJ_sub_mem
-- name    : GroundTheory.PAdicHodge.ACris.theta_logJ_sub_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:13:37.393999+00:00
-- url     : https://prove2.me/theorems/ca3c9db6-c7c4-4b36-ab3b-679c703dabc1
-- title:
--   ACris: theta log J sub mem
-- statement:
--   The ACris construction uses the theta log J sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L259-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L259-L276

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

theorem GroundTheory.PAdicHodge.ACris.theta_logJ_sub_mem {x : AInf K p} (hx : x ∈ pdIdeal K p) {c : 𝒪}
    (hc : θ x = (p : 𝒪) ^ 2 * c) : theta K p (logJ hx) - θ x ∈ Ideal.span {(p : 𝒪) ^ 3} := by sorry
