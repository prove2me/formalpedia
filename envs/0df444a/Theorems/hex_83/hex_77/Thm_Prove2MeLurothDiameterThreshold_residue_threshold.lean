-- Prove2me | Theorems.hex_83.hex_77.Thm_Prove2MeLurothDiameterThreshold_residue_threshold
-- name    : Prove2MeLurothDiameterThreshold.residue_threshold
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:26.746304+00:00
-- url     : https://prove2.me/theorems/8377e475-6664-5bc2-a5da-37445d68ad6d
-- title:
--   The exact threshold for coverage modulo one
-- statement:
--   A finite sequence of large-digit Lüroth sets with all thresholds at least two has a sum meeting every real residue modulo one if and only if the total of their diameters is at least one. [Original source](https://arxiv.org/html/2506.12513v2#S2.SS1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-diameter-condition/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-diameter-condition/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/GravgaardLeeDiameter.lean)
-- source:
--   Gravgaard and Lee, Decomposition of real numbers into sums of Lüroth sets, question following Theorem 2.3, https://arxiv.org/html/2506.12513v2#S2.SS1

import Definitions.hex_3b.hex_c3.Def_Prove2MeLurothDiameterThreshold

open Prove2MeLurothDiameterThreshold

open scoped BigOperators

theorem Prove2MeLurothDiameterThreshold.residue_threshold (n : ℕ) (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) :
    CoversResidues (familySum k) ↔ 1 ≤ totalDiameter k := by sorry
