-- Prove2me | Theorems.hex_71.hex_0f.Thm_Abuhlail2026_lemma_4_2
-- name    : Abuhlail2026.lemma_4_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T16:59:09.118772+00:00
-- url     : https://prove2.me/theorems/710f4de7-7b41-5f28-a5ba-582446d2c226
-- title:
--   Lemma 4.2: prime implies strongly irreducible
-- statement:
--   Every prime (k-prime) ideal is strongly irreducible (strongly k-irreducible).
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Lemma 4.2

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem lemma_4_2 {S : Type*} (R : Demiring S) (P : Set S) :
    (R.IsPrime P → R.IsStronglyIrreducible P) ∧
      (R.IsKPrime P → R.IsStronglyKIrreducible P) := by sorry

end Abuhlail2026
