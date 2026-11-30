-- Prove2me | Theorems.hex_b4.hex_5a.Thm_ThreeSum_LightTernaryPreparedState_Snapshot_transfer
-- name    : ThreeSum.LightTernaryPreparedState.Snapshot.transfer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:45:29.301202+00:00
-- url     : https://prove2.me/theorems/b45a9b0d-d34c-4af6-89ef-ee43b2730531
-- title:
--   Snapshot: transfer
-- statement:
--   The Snapshot construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryPreparedState.lean#L60-L74
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryPreparedState.lean#L60-L74

import Definitions.hex_a8.hex_51.Def_Submission_ThreeSum_LightTernaryPreparedWanted
import Definitions.hex_cf.hex_73.Def_Submission_ThreeSum_LightTernaryPreparedState
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightTernaryPreparedState
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.TernaryEuler ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
open ThreeSum.TernaryBankStageModel ThreeSum.LightTernaryNearPair ThreeSum.LightTernaryQueryPlan
open ThreeSum.LightTernaryPreparedWanted
set_option maxHeartbeats 6000000

theorem ThreeSum.LightTernaryPreparedState.Snapshot.transfer {lim : Limits} {N out bankValues caps cut : ℕ}
    {f g : Config} {μ ν : ℕ→ℤ} {Q : TritWord N} {E : Enumeration N f.T f.nb}
    {F G : TritWord N→ℤ} (S : Snapshot lim out bankValues caps f g μ Q E F G)
    (H : ∀ x<cut, ν x=μ x)
    (hcodes : f.bank+f.nb≤cut) (hF : f.bv+f.nb≤cut) (hG : g.bv+f.nb≤cut)
    (hH : bankValues+(N+1)*f.nb≤cut) : Snapshot lim out bankValues caps f g ν Q E F G := by sorry
