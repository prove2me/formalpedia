-- Prove2me | Theorems.hex_6d.hex_f9.Thm_KarpovKarabekyan2026_total_score
-- name    : KarpovKarabekyan2026.total_score
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:12:35.055928+00:00
-- url     : https://prove2.me/theorems/6df9fc41-a2b3-59eb-ae8b-b28c9d856fb3
-- title:
--   Total Borda score of n ballots is n m(m+1)/2
-- statement:
--   For every profile of n ballots on m alternatives the Borda scores sum to n m(m+1)/2.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Proof of Corollary 1

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem total_score {n m : ℕ} (P : Profile n m) :
    ∑ z, bordaScore P z = n * (m * (m + 1) / 2) := by
  sorry

end KarpovKarabekyan2026
