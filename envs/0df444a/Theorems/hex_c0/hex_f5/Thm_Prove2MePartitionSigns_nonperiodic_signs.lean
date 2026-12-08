-- Prove2me | Theorems.hex_c0.hex_f5.Thm_Prove2MePartitionSigns_nonperiodic_signs
-- name    : Prove2MePartitionSigns.nonperiodic_signs
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:52:50.722003+00:00
-- url     : https://prove2.me/theorems/c0f56448-112f-5ee1-9dfb-f6f7326b6570
-- title:
--   The restricted partition signs are not eventually periodic
-- statement:
--   There is no positive period q and natural threshold N such that for every n ≥ N the sign of the even-length minus odd-length partition count of n+q equals that of n. [Original source](https://arxiv.org/pdf/2202.05221#page=11) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/gawron-ulas-partition-signs/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/gawron-ulas-partition-signs/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/lean/Conjectures/GawronUlasPartitionSigns.lean)
-- source:
--   Filip Gawron and Maciej Ulas, Sign behaviour of sums of weighted numbers of partitions, Conjecture 4.3, https://arxiv.org/pdf/2202.05221#page=11

import Definitions.hex_4a.hex_c4.Def_Prove2MePartitionSigns

open Prove2MePartitionSigns

open scoped BigOperators

theorem Prove2MePartitionSigns.nonperiodic_signs  :
    ¬ ∃ q : ℕ, 0 < q ∧ ∃ N : ℕ, ∀ n ≥ N,
      (signedCount (n+q)).sign = (signedCount n).sign := by sorry
