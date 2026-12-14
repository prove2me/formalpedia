-- Prove2me | Theorems.hex_a9.hex_c2.Thm_Alimi2026BMG_lemma_6
-- name    : Alimi2026BMG.lemma_6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:03.138495+00:00
-- url     : https://prove2.me/theorems/a9c29af8-e6cb-5b4b-8ef2-db8542f78973
-- title:
--   Lemma 6: merging two mixed LAU locations
-- statement:
--   If at two mixed locations (b1, m1) and (b2, m2) every agent has utility at least 0 under the common cost q, then after merging both groups every agent still has utility at least 0, and the merged baker-to-miller ratio lies between the two original ratios.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Lemma 6

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem lemma_6 (b₁ m₁ b₂ m₂ : ℕ) (hb₁ : 0 < b₁) (hm₁ : 0 < m₁) (hb₂ : 0 < b₂) (hm₂ : 0 < m₂)
    (q : ℝ) (h₁B : 0 ≤ (m₁ : ℝ) / b₁ - q) (h₁M : 0 ≤ (b₁ : ℝ) / m₁ - q)
    (h₂B : 0 ≤ (m₂ : ℝ) / b₂ - q) (h₂M : 0 ≤ (b₂ : ℝ) / m₂ - q) :
    (0 ≤ ((m₁ + m₂ : ℕ) : ℝ) / ((b₁ + b₂ : ℕ) : ℝ) - q ∧
      0 ≤ ((b₁ + b₂ : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) - q) ∧
    min ((b₁ : ℝ) / m₁) ((b₂ : ℝ) / m₂) ≤ ((b₁ + b₂ : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) ∧
      ((b₁ + b₂ : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) ≤ max ((b₁ : ℝ) / m₁) ((b₂ : ℝ) / m₂) := by
  sorry

end Alimi2026BMG
