-- Prove2me | Theorems.hex_93.hex_9d.Thm_GroundTheory_PAdicHodge_ACris_sum_p_mul_logTermJ_sub_mem
-- name    : GroundTheory.PAdicHodge.ACris.sum_p_mul_logTermJ_sub_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:14:03.548105+00:00
-- url     : https://prove2.me/theorems/939dd78a-c055-4a21-9f77-48669dee7d8f
-- title:
--   ACris: sum p mul log Term J sub mem
-- statement:
--   The ACris construction uses the sum p mul log Term J sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L133-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L133-L162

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
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}

theorem GroundTheory.PAdicHodge.ACris.sum_p_mul_logTermJ_sub_mem {x : AInf K p} (hx : x ∈ pdIdeal K p) {k M : ℕ}
    (hM : p * (p * k + 1) ≤ M) :
    ∑ j ∈ Finset.range M, (p : ACrisZero K p) * logTermJ hx j -
      ∑ n ∈ Finset.range M, logTermJ (one_add_pow_sub_one_mem_pdIdeal hx) n ∈ 𝔭₀ ^ k := by sorry
