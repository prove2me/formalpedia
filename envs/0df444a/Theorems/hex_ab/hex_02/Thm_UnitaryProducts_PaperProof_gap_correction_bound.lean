-- Prove2me | Theorems.hex_ab.hex_02.Thm_UnitaryProducts_PaperProof_gap_correction_bound
-- name    : UnitaryProducts.PaperProof.gap_correction_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:58.66338+00:00
-- url     : https://prove2.me/theorems/ab02a0c6-87a5-5d9b-80b9-4282aabd63a5
-- title:
--   Paper Proof: gap correction bound
-- statement:
--   The exact width-two correction `𝓔₂(H)` from Example 4.5, bounded using
--   Example 5.1's endpoint, supremum, and Lipschitz estimates.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L720-L751
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L720-L751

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

theorem UnitaryProducts.PaperProof.gap_correction_bound {p K g cp D e₀ e₁ E S L : ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (hg : 0 < g) (hg2 : g ≤ 2)
    (hcp0 : 0 ≤ cp) (hcp : cp ≤ p * K * g ^ (1 - p) / (p - 1))
    (hD0 : 0 ≤ D) (hD : D ≤ 2) (he₀ : e₀ ≤ 2 ^ p) (he₁ : e₁ ≤ 2 ^ p)
    (he0 : 0 ≤ e₀) (he1 : 0 ≤ e₁)
    (hE : E ≤ cp * D * (e₀ + e₁))
    (hS0 : 0 ≤ S) (hS : S ≤ 2 ^ p * cp * D)
    (hL : L ≤ p * 4 ^ p * cp ^ 2 * D ^ 2) :
    cellConstant 2 * E + (1 / 24 + frameMult 2) * L +
      (cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2) * S ^ 2 ≤
      gapOrderCoefficient p K * g ^ (2 - 2 * p) := by sorry
