-- Prove2me | Theorems.hex_7e.hex_74.Thm_Cao2026_thm12_n5_of_thm31
-- name    : Cao2026.thm12_n5_of_thm31
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:47:55.98561+00:00
-- url     : https://prove2.me/theorems/7e74c591-7a8a-5faa-8071-f0a41f86eadc
-- title:
--   Theorem 1.2 for $n=5$, assuming Theorem 3.1
-- statement:
--   If Theorem 3.1 holds, then the spectrum of $D_5$ is in $\mathrm{RDIEP}_5$ but not in $\mathrm{SNIEP}_5$; in particular $\mathrm{RDIEP}_5\not\subseteq\mathrm{SNIEP}_5$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Lemma 3.2 and Theorem 1.2, case $n=5$

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem thm12_n5_of_thm31
    (h31 : ∀ (M : Matrix (Fin 5) (Fin 5) ℝ) (Λ : Fin 5 → ℝ), (∀ i j, 0 ≤ M i j) → M.IsSymm →
      M.charpoly = ∏ i, (X - C (Λ i)) → Antitone Λ → 0 ≤ Λ 0 + Λ 2 + Λ 3) :
    ∃ Λ : Fin 5 → ℝ, Λ ∈ RDIEP 5 ∧ Λ ∉ SNIEP 5 := by sorry

end Cao2026
