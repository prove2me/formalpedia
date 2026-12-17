-- Prove2me | Theorems.hex_58.hex_39.Thm_Sublemma_Wikipedia_wikipedia_hilbert_s_12th_problem
-- name    : Sublemma.Wikipedia.wikipedia_hilbert_s_12th_problem
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:52.763415+00:00
-- url     : https://prove2.me/theorems/5839cf65-88c2-59b0-8ff4-e610d14b3a82
-- title:
--   Abelianity of rational cyclotomic extensions
-- statement:
--   # Abelianity of rational cyclotomic extensions
--
--   Source: https://en.wikipedia.org/wiki/Hilbert%27s_twelfth_problem
--   Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
--
--   We formalize the stated rational-field case that adjoining roots of
--   unity yields abelian extensions. Any finite cyclotomic extension of
--   the rational numbers is Galois with commutative Galois group.
-- source:
--   https://en.wikipedia.org/wiki/Hilbert%27s_twelfth_problem

import Mathlib

set_option autoImplicit false

namespace Sublemma.Wikipedia
theorem wikipedia_hilbert_s_12th_problem : ∀ (L : Type) [Field L] [Algebra ℚ L] (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ L], IsAbelianGalois ℚ L := by sorry
end Sublemma.Wikipedia
