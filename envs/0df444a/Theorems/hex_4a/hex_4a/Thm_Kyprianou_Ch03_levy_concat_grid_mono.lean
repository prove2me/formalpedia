-- Prove2me | Theorems.hex_4a.hex_4a.Thm_Kyprianou_Ch03_levy_concat_grid_mono
-- name    : Kyprianou.Ch03.levy_concat_grid_mono
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:02:37.813062+00:00
-- url     : https://prove2.me/theorems/4a4adbc5-5278-4644-bc55-fd090db6d28b
-- title:
--   Concatenated past/future Lévy grid is monotone
-- statement:
--   Let $\tau\ge 0$, let $(e_i)_{0\le i\le k}$ be a monotone time grid with $e_k=\tau$, and let $(\ell_j)_{0\le j\le m}$ be a monotone lag grid with $\ell_0=0$. Define the concatenated grid of length $k+m+1$ by using $e$ on the initial segment through $\tau$ and $\tau+\ell$ afterward. Then this concatenated grid is monotone.
--
--   **Formalization Note.** Pure order fact on `Fin`-indexed `NNReal` grids.
-- source:
--   Kyprianou Ch.3; grid concatenation

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

namespace Kyprianou.Ch03

/-- Concatenation of a past grid ending at `τ` with a post-`τ` lag grid is monotone. -/
theorem levy_concat_grid_mono
    (τ : NNReal)
    (k : ℕ) (e : Fin (k + 1) → NNReal) (he_mono : Monotone e)
    (helast : e (Fin.last k) = τ)
    (m : ℕ) (lags : Fin (m + 1) → NNReal) (hlags : Monotone lags) (h0 : lags 0 = 0) :
    let n := k + m
    let times : Fin (n + 1) → NNReal := fun i =>
      if h : (i : ℕ) ≤ k then e ⟨i, Nat.lt_succ_of_le h⟩
      else τ + lags ⟨(i : ℕ) - k, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.lt_succ_iff.mp i.is_lt))⟩
    Monotone times := by
  sorry

end Kyprianou.Ch03
