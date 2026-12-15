-- Prove2me | Theorems.hex_c1.hex_9d.Thm_KarpovKarabekyan2026_not_attainable_2_2_2
-- name    : KarpovKarabekyan2026.not_attainable_2_2_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:17:09.101543+00:00
-- url     : https://prove2.me/theorems/c19d3878-7bd4-5087-9abb-66e7ded275a6
-- title:
--   The pattern (2, 2, 2) is not attainable with any odd number of voters
-- statement:
--   For every odd n there is no profile of n ballots on 6 alternatives with pattern (2, 2, 2) (index 3 is odd).
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Section 1, an instance of the parity barrier

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem not_attainable_2_2_2 (n : ℕ) (hn : Odd n) : ¬ Attainable n [2, 2, 2] := by
  sorry

end KarpovKarabekyan2026
