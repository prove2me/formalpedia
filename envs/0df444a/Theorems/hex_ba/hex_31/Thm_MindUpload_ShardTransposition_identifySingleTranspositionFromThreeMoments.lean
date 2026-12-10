-- Prove2me | Theorems.hex_ba.hex_31.Thm_MindUpload_ShardTransposition_identifySingleTranspositionFromThreeMoments
-- name    : MindUpload.ShardTransposition.identifySingleTranspositionFromThreeMoments
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T02:34:46.941343+00:00
-- url     : https://prove2.me/theorems/ba31a6b9-0f4b-5200-a203-825cc46ed88d
-- title:
--   Three checksum moments identify one swapped pair of distributed shard labels
-- statement:
--   An independent run provides reference checksums for a vector of integer counts keyed by distinct integer shard labels. The received run may have exactly one pair of unequal counts exchanged. The receiver retains only checksum discrepancies, not the original vectors. For each degree $r=1,2,3$, the checksum is the sum of each count times its label to power $r$. A swap at labels $i<j$ with original count difference $a=x_i-x_j\ne 0$ changes that checksum by
--   $$
--   D_r=a(j^r-i^r).
--   $$
--
--   Prove that if two such swaps at labels $i<j$ and $k<\ell$ with nonzero differences $a$ and $b$ yield identical $D_1,D_2,D_3$, then $i=k$, $j=\ell$, and $a=b$. In addition, prove that $D_1,D_2$ alone can coincide even when the two smaller labels differ. The unweighted total cannot distinguish any swaps and is not used.
--
--   The public Distributed Mind Uploading example checks integer outputs from independently run jobs. This model studies whether a particular aggregation mistake can still be localized after individual records are lost. It assumes exact integer arithmetic, a trusted reference, and one exchange of unequal entries; it is not an integrity guarantee for arbitrary combinations of errors.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MindUpload.ShardTransposition

theorem identifySingleTranspositionFromThreeMoments :
    (∀ (i j k l a b : ℤ), i < j → k < l → a ≠ 0 → b ≠ 0 →
      a*(j-i) = b*(l-k) →
      a*(j^2-i^2) = b*(l^2-k^2) →
      a*(j^3-i^3) = b*(l^3-k^3) →
      i = k ∧ j = l ∧ a = b) ∧
    (∃ i j k l a b : ℤ,
      i < j ∧ k < l ∧ a ≠ 0 ∧ b ≠ 0 ∧ i ≠ k ∧
      a*(j-i) = b*(l-k) ∧ a*(j^2-i^2) = b*(l^2-k^2)) := by sorry

end MindUpload.ShardTransposition
