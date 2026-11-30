-- Prove2me | Theorems.hex_4d.hex_88.Thm_Nikodym_Scaffold_card_prod_ge
-- name    : Nikodym.Scaffold.card_prod_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:11.612561+00:00
-- url     : https://prove2.me/theorems/4d887a6f-ae9c-4a48-96b2-9ddd3151f89b
-- title:
--   Scaffold: card prod ge
-- statement:
--   Blueprint E01 (main statement): the size of the product set. Under `Scaffold`, `K₀ > 0`,
--   `Fintype.card ι = n ≥ 1`, `k = h - 1 ≥ 1`, `q ≥ 2^(n 2^k)`, with `ρ = rho n k` and `γ = gamma`,
--   if `A` satisfies the C01 bound with `T = γ M` and `B` satisfies the C02 bound (as produced by
--   `exists_trace_fiber` and `exists_energy_fiber`), then
--
--   `|A|^k |B| ≥ E01const n k K₀ · q^((k+1) - 2⁻¹^k - 3(k+1)/n)`,
--
--   where `E01const n k K₀ > 0` depends only on `n`, `k` and `K₀`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L249-L290
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L249-L290

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

theorem Nikodym.Scaffold.card_prod_ge (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) (hcard : Fintype.card ι = n)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 2 ^ (n * 2 ^ k) ≤ q) {A : Finset R}
    (hA : (gamma * Params.M n q / (Fintype.card ι * K₀)) ^ Fintype.card ι /
      ((2 * Fintype.card ι + 1) * (gamma * Params.M n q)) ≤ (A.card : ℝ))
    {B : Finset (Fin k → R)}
    (hB : ((digitSpace S n q k (rho n k)).card : ℝ) /
      (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) ≤ B.card) :
    E01const n k K₀ * (q : ℝ) ^ ((k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n) ≤
      (A.card : ℝ) ^ k * B.card := by sorry
