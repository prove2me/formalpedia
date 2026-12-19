-- Prove2me | Theorems.hex_9b.hex_7f.Thm_Gabric2026_lem_center_spacing
-- name    : Gabric2026.lem_center_spacing
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:10:10.051763+00:00
-- url     : https://prove2.me/theorems/9b7fe523-c200-5302-ab4c-69ec788b77e5
-- title:
--   Lemma 12: centers at distance delta force least period <= 2 delta
-- statement:
--   If two occurrences of nonempty palindromes in a word have centers at distance delta > 0, the shorter one has least period at most 2 delta.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Lemma 12

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem lem_center_spacing {α : Type*} [DecidableEq α] (w : List α) (i₁ ℓ₁ i₂ ℓ₂ : ℕ)
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hw₁ : i₁ + ℓ₁ ≤ w.length) (hw₂ : i₂ + ℓ₂ ≤ w.length)
    (hp₁ : ((w.drop i₁).take ℓ₁).reverse = (w.drop i₁).take ℓ₁)
    (hp₂ : ((w.drop i₂).take ℓ₂).reverse = (w.drop i₂).take ℓ₂)
    (hne : 2 * i₁ + ℓ₁ ≠ 2 * i₂ + ℓ₂) (hle : ℓ₁ ≤ ℓ₂) :
    (per ((w.drop i₁).take ℓ₁) : ℤ) ≤ |((2 * i₁ + ℓ₁ : ℕ) : ℤ) - ((2 * i₂ + ℓ₂ : ℕ) : ℤ)| := by
  sorry

end Gabric2026
