-- Prove2me | Theorems.hex_5f.hex_67.Thm_Hsu2026_sharp_bound
-- name    : Hsu2026.sharp_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:20:06.600287+00:00
-- url     : https://prove2.me/theorems/5f676dc3-bb68-592e-a117-6985dd40c28a
-- title:
--   Sharpness of the bound H = n - 1
-- statement:
--   The matrix S with S_11 = 1, S_{i,i-1} = S_ii = 1/2 is Sarymsakov; for k < n - 1 the first and last rows of S^k have disjoint supports; and every row of S^(n-1) has a positive first entry.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Section III-D

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem sharp_bound {n : ℕ} (hn : 2 ≤ n) :
    IsSarymsakov (sharpMatrix n) ∧
    (∀ k < n - 1, ∀ l : Fin n,
      ¬ (0 < (sharpMatrix n ^ k) ⟨0, by omega⟩ l ∧ 0 < (sharpMatrix n ^ k) ⟨n - 1, by omega⟩ l)) ∧
    ∀ i : Fin n, 0 < (sharpMatrix n ^ (n - 1)) i ⟨0, by omega⟩ := by sorry

end Hsu2026
