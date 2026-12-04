-- Prove2me | Theorems.hex_6f.hex_77.Thm_MindUpload_Engram_recallReversalRobust_iff
-- name    : MindUpload.Engram.recallReversalRobust_iff
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T22:38:16.411192+00:00
-- url     : https://prove2.me/theorems/6f77e6dd-3bf2-572a-b015-c15380c5794e
-- title:
--   When is a recall-rate reversal robust to a shared count-correction budget?
-- statement:
--   Two fictional experiments compare the same two memory protocols at different delays, using four separate cohorts. The claimed reversal is that protocol A leads at the early delay and protocol B leads at the late delay. For each delay, label the cohort claimed to lead as $L$ and the other cohort as $T$. Write $n_L,n_T>0$ for their fixed sizes and $r_L,r_T$ for their recorded recall counts. Allow up to $c_L\le r_L$ corrections removing a recorded recall in $L$, and up to $c_T\le n_T-r_T$ corrections adding one in $T$. Each correction costs one unit, and the two delays share a total budget of $k$ corrections. A tie does not count as a lead.
--
--   For nonnegative weights $a,b$ and integer caps $c,d$, define
--   $$
--   D_k(c,d;a,b)=
--   \begin{cases}
--   a\min(c,k)+b\min(d,k-\min(c,k)),&a\ge b,\\
--   b\min(d,k)+a\min(c,k-\min(d,k)),&a<b.
--   \end{cases}
--   $$
--   Prove that the strict reversal survives every admissible allocation of the shared budget if and only if the following inequality holds separately for both delays, with each delay's own leader and trailer:
--   $$
--   r_L n_T-r_T n_L > D_k(c_L,c_T;n_T,n_L).
--   $$
--   The formal comparison is written without signed subtraction. This criterion audits the robustness of a recorded fictional comparison to count corrections, including unequal cohort sizes. It neither infers the delayed result from the early result nor estimates a biological memory effect.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Data.Nat.Basic
namespace MindUpload.Engram

def budgetDrop (budget capA capB weightA weightB : ℕ) : ℕ :=
  if weightB ≤ weightA
    then weightA * min capA budget + weightB * min capB (budget - min capA budget)
    else weightB * min capB budget + weightA * min capA (budget - min capB budget)

structure DirectedCohorts where
  nLeader : ℕ
  nTrailer : ℕ
  leaderRecall : ℕ
  trailerRecall : ℕ
  leaderCap : ℕ
  trailerCap : ℕ
  leaderNonempty : 0 < nLeader
  trailerNonempty : 0 < nTrailer
  leaderRecallValid : leaderRecall ≤ nLeader
  trailerRecallValid : trailerRecall ≤ nTrailer
  leaderCapValid : leaderCap ≤ leaderRecall
  trailerCapValid : trailerCap ≤ nTrailer - trailerRecall

def DirectedCohorts.lead (c : DirectedCohorts) (removed added : ℕ) : Prop :=
  (c.trailerRecall + added) * c.nLeader < (c.leaderRecall - removed) * c.nTrailer

def DirectedCohorts.robustTest (c : DirectedCohorts) (k : ℕ) : Prop :=
  c.trailerRecall * c.nLeader + budgetDrop k c.leaderCap c.trailerCap c.nTrailer c.nLeader
  < c.leaderRecall * c.nTrailer

end MindUpload.Engram

namespace MindUpload.Engram

theorem recallReversalRobust_iff (early late : DirectedCohorts) (k : ℕ) :
    (∀ eRem eAdd lRem lAdd : ℕ, eRem ≤ early.leaderCap → eAdd ≤ early.trailerCap →
      lRem ≤ late.leaderCap → lAdd ≤ late.trailerCap → eRem + eAdd + lRem + lAdd ≤ k →
      early.lead eRem eAdd ∧ late.lead lRem lAdd) ↔
    early.robustTest k ∧ late.robustTest k := by sorry
end MindUpload.Engram
