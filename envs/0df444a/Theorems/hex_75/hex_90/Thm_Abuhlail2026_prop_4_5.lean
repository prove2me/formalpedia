-- Prove2me | Theorems.hex_75.hex_90.Thm_Abuhlail2026_prop_4_5
-- name    : Abuhlail2026.prop_4_5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T16:59:21.359108+00:00
-- url     : https://prove2.me/theorems/75908984-5f2c-537a-bace-7e7577e74ad2
-- title:
--   Proposition 4.5: bi-nucleus demirings
-- statement:
--   In a bi-nucleus demiring, an ideal is strongly k-irreducible (k-irreducible) iff it is subtractive and strongly irreducible (irreducible).
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Proposition 4.5

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem prop_4_5 {S : Type*} (R : Demiring S) (hB : R.IsBiNucleus) (P : Set S) :
    (R.IsStronglyKIrreducible P ↔ R.IsSubtractive P ∧ R.IsStronglyIrreducible P) ∧
      (R.IsKIrreducible P ↔ R.IsSubtractive P ∧ R.IsIrreducible P) := by sorry

end Abuhlail2026
