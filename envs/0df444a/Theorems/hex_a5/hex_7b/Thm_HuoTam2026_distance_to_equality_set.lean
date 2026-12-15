-- Prove2me | Theorems.hex_a5.hex_7b.Thm_HuoTam2026_distance_to_equality_set
-- name    : HuoTam2026.distance_to_equality_set
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T17:17:08.367451+00:00
-- url     : https://prove2.me/theorems/a57b5e25-c327-5441-90cc-843153ea6857
-- title:
--   Theorem 4.1: distance to the equality set (open)
-- statement:
--   Delta >= sum w ||Z_i - |W| ||_F^2 >= tr V + ||W - (Re W)_+||_F^2; (Re W)_+ is the unique minimiser over 0 <= A < I; ||W - H_+||_F^2 = ||H_-||_F^2 + ||Im W||_F^2; with the paper's equality cases.
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Theorem 4.1

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem distance_to_equality_set {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z)
    (hH : (rePart (wMean w Z)).IsHermitian) :
    ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) ≤ logGap w Z ∧
      (trace (variance w Z)).re + frobSq (wMean w Z - posPart hH) ≤
        ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) ∧
      (posPart hH).PosSemidef ∧ (1 - posPart hH).PosDef ∧
      (∀ A : Matrix n n ℂ, A.PosSemidef → (1 - A).PosDef →
        (trace (variance w Z)).re + frobSq (wMean w Z - posPart hH) ≤
            ∑ i, w i * frobSq (Z i - A) ∧
          (∑ i, w i * frobSq (Z i - A) =
              (trace (variance w Z)).re + frobSq (wMean w Z - posPart hH) → A = posPart hH)) ∧
      frobSq (wMean w Z - posPart hH) = frobSq (negPart hH) + frobSq (imPart (wMean w Z)) ∧
      (∑ i, w i * frobSq (Z i - absMat (wMean w Z)) = logGap w Z ↔
        ∃ A : Matrix n n ℂ, A.PosSemidef ∧ ∀ i, Z i = A) ∧
      ((trace (variance w Z)).re + frobSq (wMean w Z - posPart hH) =
          ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) ↔ (wMean w Z).PosSemidef) := by
  sorry

end HuoTam2026
