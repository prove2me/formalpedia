-- Prove2me | Theorems.hex_5e.hex_fd.Thm_Abuhlail2026_thm_2_14
-- name    : Abuhlail2026.thm_2_14
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T16:49:22.714452+00:00
-- url     : https://prove2.me/theorems/5efd8ba4-5381-561b-b2b9-cc6de7625634
-- title:
--   Theorem 2.14: primeness follows the exchange principle
-- statement:
--   A subtractive ideal of a demiring is prime if and only if it is k-prime.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Theorem 2.14

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem thm_2_14 {S : Type*} (R : Demiring S) (P : Set S) (hP : R.IsKIdeal P) :
    R.IsPrime P ↔ R.IsKPrime P := by sorry

end Abuhlail2026
