-- Prove2me | Theorems.hex_bb.hex_80.Thm_GroundTheory_PAdicHodge_ACris_tendsto_theta_logTeich
-- name    : GroundTheory.PAdicHodge.ACris.tendsto_theta_logTeich
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:21:54.667268+00:00
-- url     : https://prove2.me/theorems/bb803baa-94ae-5ec6-ac8a-4b99b93413dc
-- title:
--   ACris: tendsto theta log Teich
-- statement:
--   The ACris construction uses the tendsto theta log Teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L88-L97

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
variable [CharZero K]

theorem GroundTheory.PAdicHodge.ACris.tendsto_theta_logTeich {x : 𝒪♭} (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)}) :
    Filter.Tendsto (fun N => ∑ n ∈ Finset.range N,
        (-1) ^ n * (((PreTilt.untilt x : 𝒪) : K) - 1) ^ (n + 1) / ((n + 1 : ℕ) : K))
      Filter.atTop (nhds ((theta K p (logTeich hx) : 𝒪) : K)) := by sorry
