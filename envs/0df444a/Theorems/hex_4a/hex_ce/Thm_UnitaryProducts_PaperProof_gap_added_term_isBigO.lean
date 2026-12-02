-- Prove2me | Theorems.hex_4a.hex_ce.Thm_UnitaryProducts_PaperProof_gap_added_term_isBigO
-- name    : UnitaryProducts.PaperProof.gap_added_term_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:19:01.928983+00:00
-- url     : https://prove2.me/theorems/4acebf3b-647d-5043-a19f-8349dcb2dde9
-- title:
--   Paper Proof: gap added term is Big O
-- statement:
--   The runtime-divided form of the width-two correction estimate, used in
--   the discussion of the inverse-gap product bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L687-L716
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L687-L716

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

theorem UnitaryProducts.PaperProof.gap_added_term_isBigO {ι : Type*} (l : Filter ι) {p K : ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (g cp D e₀ e₁ T : ι → ℝ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ 2) (hT : ∀ i, 0 < T i)
    (hcp0 : ∀ i, 0 ≤ cp i)
    (hcp : ∀ i, cp i ≤ p * K * g i ^ (1 - p) / (p - 1))
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ 2)
    (he₀ : ∀ i, 0 ≤ e₀ i ∧ e₀ i ≤ 2 ^ p)
    (he₁ : ∀ i, 0 ≤ e₁ i ∧ e₁ i ≤ 2 ^ p) :
    let c₀ := cellConstant 2
    let b := cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2
    (fun i ↦ cp i * D i / T i * (c₀ * (e₀ i + e₁ i) +
      4 ^ p * (p / 24 + p * frameMult 2 + b) * cp i * D i)) =O[l]
      (fun i ↦ g i ^ (2 - 2 * p) / T i) := by sorry
