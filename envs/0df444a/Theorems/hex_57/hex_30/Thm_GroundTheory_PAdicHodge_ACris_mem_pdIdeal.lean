-- Prove2me | Theorems.hex_57.hex_30.Thm_GroundTheory_PAdicHodge_ACris_mem_pdIdeal
-- name    : GroundTheory.PAdicHodge.ACris.mem_pdIdeal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:51:07.611044+00:00
-- url     : https://prove2.me/theorems/57309022-d584-5e5c-8aeb-bd3c2ff8b032
-- title:
--   ACris: mem pd Ideal
-- statement:
--   The ACris construction uses the mem pd Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L46-L47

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

theorem GroundTheory.PAdicHodge.ACris.mem_pdIdeal {x : AInf K p} : x ∈ pdIdeal K p ↔ ∀ n, dpow n x ∈ ACrisZero K p := by sorry
