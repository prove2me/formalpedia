-- Prove2me | Theorems.hex_a6.hex_62.Thm_Combinatorics_ArithmeticProgression_exists_of_density_nat_atTop
-- name    : Combinatorics.ArithmeticProgression.exists_of_density_nat_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:21.536226+00:00
-- url     : https://prove2.me/theorems/a6627810-4c06-5e57-a94e-31090781a499
-- title:
--   Arithmetic Progression: exists of density nat at Top
-- statement:
--   **Szemeredi's theorem**: for a positive density `δ`, every sufficiently large `n` has the
--   property that any subset of `range n` of size at least `δ * n` contains an arithmetic progression
--   of length `k`, i.e. `k` terms `a, a + d, a + 2 * d, …` with `d ≠ 0`.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/Solution.lean#L48-L56
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/Solution.lean#L48-L56

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_ad.hex_bc.Def_DensityHalesJewett_Solution
set_option autoImplicit true
@[expose] public section
public section
open Filter Finset
open Combinatorics
open Combinatorics Combinatorics.ArithmeticProgression

theorem Combinatorics.ArithmeticProgression.exists_of_density_nat_atTop (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ range n → δ * n ≤ #A →
      ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : Fin k, a + i * d ∈ A := by sorry
