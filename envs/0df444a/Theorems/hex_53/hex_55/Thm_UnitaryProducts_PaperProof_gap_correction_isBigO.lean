-- Prove2me | Theorems.hex_53.hex_55.Thm_UnitaryProducts_PaperProof_gap_correction_isBigO
-- name    : UnitaryProducts.PaperProof.gap_correction_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:59.54016+00:00
-- url     : https://prove2.me/theorems/535536c3-b4d4-5a32-92a4-9db53254812f
-- title:
--   Paper Proof: gap correction is Big O
-- statement:
--   The sentence `𝓔₂(H) = O(Γstar^(2-2p))` following Example 5.1, for the
--   actual width-two coefficient of Example 4.5. The bounds are uniform over paths
--   with fixed `p,K`; `E,S,L` denote their endpoint sum, derivative norm, and
--   Lipschitz constant.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L757-L783
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L757-L783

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

theorem UnitaryProducts.PaperProof.gap_correction_isBigO {ι : Type*} (l : Filter ι) {p K : ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (g cp D e₀ e₁ E S L : ι → ℝ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ 2)
    (hcp0 : ∀ i, 0 ≤ cp i)
    (hcp : ∀ i, cp i ≤ p * K * g i ^ (1 - p) / (p - 1))
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ 2)
    (he₀ : ∀ i, 0 ≤ e₀ i ∧ e₀ i ≤ 2 ^ p)
    (he₁ : ∀ i, 0 ≤ e₁ i ∧ e₁ i ≤ 2 ^ p)
    (hE : ∀ i, 0 ≤ E i ∧ E i ≤ cp i * D i * (e₀ i + e₁ i))
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 2 ^ p * cp i * D i)
    (hL : ∀ i, 0 ≤ L i ∧ L i ≤ p * 4 ^ p * cp i ^ 2 * D i ^ 2) :
    (fun i ↦ cellConstant 2 * E i + (1 / 24 + frameMult 2) * L i +
      (cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2) * S i ^ 2) =O[l]
      (fun i ↦ g i ^ (2 - 2 * p)) := by sorry
