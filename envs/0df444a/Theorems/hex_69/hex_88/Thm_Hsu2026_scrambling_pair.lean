-- Prove2me | Theorems.hex_69.hex_88.Thm_Hsu2026_scrambling_pair
-- name    : Hsu2026.scrambling_pair
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:20:53.379153+00:00
-- url     : https://prove2.me/theorems/69888576-bb2a-540d-bcc1-d74fe856dec4
-- title:
--   Scrambling matrices need not be cross-Sarymsakov
-- statement:
--   For n >= 2, A = 1 e_1^T and B = 1 e_2^T are scrambling, A^L = A and B^L = B for L >= 1, rows of A^L and B^L never share a positive column, and the pair fails condition (7), so {A, B} is not cross-Sarymsakov.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Section II-B

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem scrambling_pair {n : ℕ} (hn : 2 ≤ n) :
    let A : Mat n := fun _ j => if j = ⟨0, by omega⟩ then 1 else 0
    let B : Mat n := fun _ j => if j = ⟨1, by omega⟩ then 1 else 0
    IsScrambling A ∧ IsScrambling B ∧ (∀ L, 1 ≤ L → A ^ L = A ∧ B ^ L = B) ∧
      (∀ L, 1 ≤ L → ∀ i j l, ¬ (0 < (A ^ L) i l ∧ 0 < (B ^ L) j l)) ∧
      ¬ IsCrossSarymsakov ({A, B} : Set (Mat n)) := by sorry

end Hsu2026
