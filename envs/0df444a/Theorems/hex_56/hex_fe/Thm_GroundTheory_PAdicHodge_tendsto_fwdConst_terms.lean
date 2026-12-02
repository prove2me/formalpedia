-- Prove2me | Theorems.hex_56.hex_fe.Thm_GroundTheory_PAdicHodge_tendsto_fwdConst_terms
-- name    : GroundTheory.PAdicHodge.tendsto_fwdConst_terms
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:48:15.132792+00:00
-- url     : https://prove2.me/theorems/56fee8d9-8b40-435f-9f26-16de1e27e93d
-- title:
--   PAdic Hodge: tendsto fwd Const terms
-- statement:
--   The PAdic Hodge construction uses the tendsto fwd Const terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMApprox.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMApprox.lean#L38-L43

import Mathlib
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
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

theorem GroundTheory.PAdicHodge.tendsto_fwdConst_terms {q : ℕ} (hq : 2 ≤ q) (c : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) :
    Tendsto (fun k : ℕ => ρ ^ (-((c * k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (q ^ k - 1)) atTop (𝓝 0) := by sorry
