-- Prove2me | Theorems.hex_76.hex_03.Thm_Nikodym_Scaffold_card_energyFiber_ge
-- name    : Nikodym.Scaffold.card_energyFiber_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:49:07.119134+00:00
-- url     : https://prove2.me/theorems/76030df9-9d5a-5121-9009-0e653c298c0e
-- title:
--   Scaffold: card energy Fiber ge
-- statement:
--   Blueprint E01: the size of the energy fiber. If `B` satisfies the C02 bound
--   `|W| / (2^k ∏ D_{i+2}^2) ≤ |B|` (as produced by `exists_energy_fiber`), then
--   `|B| ≥ (ρ / (2 n K₀))^(n k) 2⁻¹^k q^(1 - 2⁻¹^k - 2k/n)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L165-L193
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L165-L193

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

theorem Nikodym.Scaffold.card_energyFiber_ge (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀)
    (hcard : Fintype.card ι = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 2 ^ (n * 2 ^ k) ≤ q) (hρ : 0 ≤ ρ)
    {B : Finset (Fin k → R)}
    (hB : ((digitSpace S n q k ρ).card : ℝ) /
      (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) ≤ B.card) :
    (ρ / (2 * n * K₀)) ^ (n * k) * (2 : ℝ)⁻¹ ^ k *
      (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n) ≤ (B.card : ℝ) := by sorry
