-- Prove2me | Theorems.hex_84.hex_65.Thm_UnitaryProducts_PaperProof_gap_energy_inverse_isBigO
-- name    : UnitaryProducts.PaperProof.gap_energy_inverse_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:19:24.617482+00:00
-- url     : https://prove2.me/theorems/84659ce3-7f5f-5837-9cd0-fc015e7cf77c
-- title:
--   Paper Proof: gap energy inverse is Big O
-- statement:
--   The actual energy coefficient in Example 5.1 has inverse-gap order
--   through the endpoint `p=3/2`, with the measure constant `K` fixed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L839-L857
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L839-L857

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.gap_energy_inverse_isBigO {ι : Type*} (l : Filter ι) {p K : ℝ}
    (hp : 1 < p) (hp_upper : p ≤ 3 / 2) (hK : 0 ≤ K) (H : ι → ℝ → 𝕄)
    (g cp D e₀ e₁ L : ι → ℝ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ 2)
    (hcp0 : ∀ i, 0 ≤ cp i)
    (hcp : ∀ i, cp i ≤ p * K * g i ^ (1 - p) / (p - 1))
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ 2)
    (he₀ : ∀ i, 0 ≤ e₀ i ∧ e₀ i ≤ 2 ^ p)
    (he₁ : ∀ i, 0 ≤ e₁ i ∧ e₁ i ≤ 2 ^ p)
    (hE : ∀ i, ‖derivWithin (H i) (Icc (0 : ℝ) 1) 0‖ +
      ‖derivWithin (H i) (Icc (0 : ℝ) 1) 1‖ ≤ cp i * D i * (e₀ i + e₁ i))
    (hS : ∀ i, 0 ≤ unitSupNorm (derivWithin (H i) (Icc (0 : ℝ) 1)) ∧
      unitSupNorm (derivWithin (H i) (Icc (0 : ℝ) 1)) ≤ 2 ^ p * cp i * D i)
    (hL : ∀ i, 0 ≤ L i ∧ L i ≤ p * 4 ^ p * cp i ^ 2 * D i ^ 2) :
    (fun i ↦ hamiltonianEnergy 2 (L i) (H i)) =O[l]
      (fun i ↦ 1 / g i) := by sorry
