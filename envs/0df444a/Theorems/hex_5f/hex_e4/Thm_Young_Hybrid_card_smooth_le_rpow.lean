-- Prove2me | Theorems.hex_5f.hex_e4.Thm_Young_Hybrid_card_smooth_le_rpow
-- name    : Young.Hybrid.card_smooth_le_rpow
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:19.545157+00:00
-- url     : https://prove2.me/theorems/5fe42fc3-e1d5-5d43-b0ab-a28bb8682f91
-- title:
--   Smooth numbers are sparse
-- statement:
--   **Smooth numbers are sparse**: $#{1 \le  n \le  X : n \mid  m^\infty } \ll _\varepsilon  X^\varepsilon  m^\varepsilon $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SmoothCount`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/SmoothCount.lean#L136-L162

import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.card_smooth_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (X : ℝ), m ≠ 0 → 1 ≤ X →
      (#((Icc 1 ⌊X⌋₊).filter fun n ↦ n.primeFactors ⊆ m.primeFactors) : ℝ) ≤
        C * X ^ ε * (m : ℝ) ^ ε := by sorry
