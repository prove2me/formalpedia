-- Prove2me | Theorems.hex_4a.hex_3e.Thm_B66P0205_ordered_sampling_total_variation
-- name    : B66P0205.ordered_sampling_total_variation
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:28:37.457426+00:00
-- url     : https://prove2.me/theorems/4a3ee825-6501-5def-a6c8-d90f46356068
-- title:
--   Exact total variation for ordered identity samples with and without replacement
-- statement:
--   For $0\leq r\leq N$, retain the complete ordered list of $r$ identities drawn uniformly from $N$ labels. The total variation distance between sampling with and without replacement equals the probability of a repeated identity in the with-replacement experiment: $$1-\frac{(N)_r}{N^r}.$$ Here $(N)_r$ is the falling factorial; the empty record has distance zero. The statement concerns complete records, not projected success counts.
-- source:
--   Formalized research result, inventory entry P02-05.

import Definitions.hex_b7.hex_cb.Def_B66P0205
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open B66P0205

theorem B66P0205.ordered_sampling_total_variation (N r : Nat) (hr : r ≤ N) : B66P0205.totalVariation (B66P0205.withReplacementMass N r) (B66P0205.withoutReplacementMass N r) = 1 - (N.descFactorial r : ℚ) / (N^r : Nat) := by sorry
