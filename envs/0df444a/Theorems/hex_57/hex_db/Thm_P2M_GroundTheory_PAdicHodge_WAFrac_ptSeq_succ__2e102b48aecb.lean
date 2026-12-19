-- Prove2me | Theorems.hex_57.hex_db.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_ptSeq_succ__2e102b48aecb
-- name    : P2M_GroundTheory_PAdicHodge_WAFrac_ptSeq_succ__2e102b48aecb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:03:58.581485+00:00
-- url     : https://prove2.me/theorems/57dbf8b9-2109-58ae-a96b-1eaeaafdc120
-- title:
--   P2 M Ground Theory PAdic Hodge WAFrac pt Seq succ  2e102b48aecb: P2 M Ground Theory PAdic Hodge WAFrac pt Seq succ  2e102b48aecb
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAFrac pt Seq succ  2e102b48aecb construction uses the P2 M Ground Theory PAdic Hodge WAFrac pt Seq succ  2e102b48aecb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L227-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L227-L228

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p

theorem P2M_GroundTheory_PAdicHodge_WAFrac_ptSeq_succ__2e102b48aecb (P0 : (𝓣).Pt) (n : ℕ) : ptSeq P0 (n + 1) = ptSeq (frobPt P0) n := by sorry

alias «GroundTheory».«PAdicHodge».«WAFrac».«ptSeq_succ'» := P2M_GroundTheory_PAdicHodge_WAFrac_ptSeq_succ__2e102b48aecb
