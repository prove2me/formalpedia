-- Prove2me | Theorems.hex_cc.hex_78.Thm_MindUpload_TemporalPurge_exactChronologicalPurgeBudget
-- name    : MindUpload.TemporalPurge.exactChronologicalPurgeBudget
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T16:36:06.356361+00:00
-- url     : https://prove2.me/theorems/cc78b3c1-df44-5160-ad6d-7408cee65e6f
-- title:
--   Exact boundary deletion budget for chronological windows with unequal strides
-- statement:
--   A chronological EEG evaluation splits anchors from one recording into an earlier training block and a later test block. The gap between their nearest anchors is $g$. Training anchors have integer stride $s$ and test anchors have integer stride $t$, with $s\ge t>0$. Each training example depends on a half-open interval ending $R$ sample ticks after its anchor, and each test example depends on a half-open interval starting $L$ ticks before its anchor. Include any feature or label context in these bounds. To keep all retained training dependencies at or before all retained test dependencies, the anchor gap must be at least $H=R+L$; equality is allowed because the intervals are half-open.
--
--   Allow removal of at most $A$ training anchors from the end and $B$ test anchors from the beginning, with both caps chosen so that at least one anchor survives on each side. The total deletion budget is $K$. Removing $i,j$ from the respective ends changes the gap to $g+si+tj$. Prove that some feasible removal attains the required gap if and only if
--   $$H\le g+s\min(A,K)+t\min(B,K-\min(A,K)).$$
--   Thus using the faster-growing side up to its cap and then the other side achieves the largest possible gap. This addresses reuse of raw samples under finite, fixed dependency bounds; it does not check participant separation, fitted preprocessing, or every other source of evaluation leakage.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Tactic.Ring

namespace MindUpload.TemporalPurge

theorem exactChronologicalPurgeBudget
    (A B K s t g H : ℕ) (hst : t ≤ s) :
    (∃ i j : ℕ, i ≤ A ∧ j ≤ B ∧ i+j ≤ K ∧ H ≤ g+s*i+t*j) ↔
      H ≤ g+s*(min A K)+t*(min B (K-min A K)) := by sorry

end MindUpload.TemporalPurge
