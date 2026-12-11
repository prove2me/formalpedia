-- Prove2me | Theorems.hex_48.hex_e7.Thm_Abuhlail2026_thm_4_9
-- name    : Abuhlail2026.thm_4_9
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T16:59:44.383032+00:00
-- url     : https://prove2.me/theorems/48e78bc3-1029-5084-ae4c-427afc751531
-- title:
--   Theorem 4.9: minimal strongly irreducible ideals
-- statement:
--   Under the SICP (k-SICP), every proper (subtractive) ideal $I$ lies in an ideal minimal among the strongly irreducible (strongly k-irreducible) ideals containing $I$.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Theorem 4.9

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem thm_4_9 {S : Type*} (R : Demiring S) :
    (R.HasSICP → ∀ I, R.IsIdeal I → I ≠ Set.univ → ∃ P, I ⊆ P ∧ R.IsStronglyIrreducible P ∧
      ∀ Q, I ⊆ Q → R.IsStronglyIrreducible Q → Q ⊆ P → Q = P) ∧
    (R.HasKSICP → ∀ I, R.IsKIdeal I → I ≠ Set.univ → ∃ P, I ⊆ P ∧ R.IsStronglyKIrreducible P ∧
      ∀ Q, I ⊆ Q → R.IsStronglyKIrreducible Q → Q ⊆ P → Q = P) := by sorry

end Abuhlail2026
