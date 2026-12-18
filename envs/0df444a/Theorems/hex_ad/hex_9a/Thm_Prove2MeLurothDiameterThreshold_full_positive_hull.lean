-- Prove2me | Theorems.hex_ad.hex_9a.Thm_Prove2MeLurothDiameterThreshold_full_positive_hull
-- name    : Prove2MeLurothDiameterThreshold.full_positive_hull
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:48.12724+00:00
-- url     : https://prove2.me/theorems/ad9a4f61-c0ff-5d3f-8d4d-81986d1e87af
-- title:
--   Exact positive hull at and above total diameter one
-- statement:
--   For any finite sequence of thresholds kᵢ≥2 with total a=∑(kᵢ−1)/(kᵢ(kᵢ−1)−1)≥1, the ordinary sum of the corresponding large-digit Lüroth sets is exactly (0,a]. [Original source](https://arxiv.org/html/2506.12513v2#S2.SS1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-diameter-condition/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-diameter-condition/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/GravgaardLeeDiameter.lean)
-- source:
--   Gravgaard and Lee, Decomposition of real numbers into sums of Lüroth sets, question following Theorem 2.3, https://arxiv.org/html/2506.12513v2#S2.SS1

import Definitions.hex_3b.hex_c3.Def_Prove2MeLurothDiameterThreshold

open Prove2MeLurothDiameterThreshold

open scoped BigOperators

theorem Prove2MeLurothDiameterThreshold.full_positive_hull (n : ℕ) (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i)
    (h : 1 ≤ totalDiameter k) :
    familySum k = Set.Ioc 0 (totalDiameter k) := by sorry
