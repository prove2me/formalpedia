-- Prove2me | Theorems.hex_8c.hex_b7.Thm_Prove2MeThueMorsePositiveExceptions_both_lower_density_bounds
-- name    : Prove2MeThueMorsePositiveExceptions.both_lower_density_bounds
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:39:48.09112+00:00
-- url     : https://prove2.me/theorems/8cb749e1-b3d1-5451-9495-5af70c58ef28
-- title:
--   Positive lower density in both residue classes
-- statement:
--   For T², the indices n for which the sign at 3n is different from +1 have lower density at least 1/512. The indices for which the sign at 3n+1 is different from −1 have lower density at least 1/256. [Original source](https://arxiv.org/pdf/1703.01955) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gawron-miska-ulas-thue-morse-sign-density/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gawron-miska-ulas-thue-morse-sign-density/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gawron-miska-ulas-thue-morse-sign-density/LEAN.md)
-- source:
--   Gawron, Miska and Ulas, Arithmetic properties of coefficients of powers of the Thue–Morse generating series, Conjecture 5.8, https://arxiv.org/pdf/1703.01955

import Definitions.hex_26.hex_77.Def_Prove2MeThueMorsePositiveExceptions

open Prove2MeThueMorsePositiveExceptions

open scoped BigOperators

theorem Prove2MeThueMorsePositiveExceptions.both_lower_density_bounds :
    (1/512 : ℝ) ≤ exceptionLowerDensity 0 ∧
    (1/256 : ℝ) ≤ exceptionLowerDensity 1 := by sorry
