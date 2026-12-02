-- Prove2me | Theorems.hex_9b.hex_73.Thm_UnitaryProducts_PaperProof_gap_truncated_factor_count
-- name    : UnitaryProducts.PaperProof.gap_truncated_factor_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:19:53.284183+00:00
-- url     : https://prove2.me/theorems/9b7339e1-2a1c-5b38-824b-d6a0cc854457
-- title:
--   Paper Proof: gap truncated factor count
-- statement:
--   The inverse-gap count after Example 5.1, including entry truncation.
--   The cited continuous estimate and the preceding correction estimate give
--   `M ≤ K/g`. Example 4.5 then supplies the stated accuracy for every truncation
--   meeting its bit budget, with at most `(2K+2)/(δg)` factors.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L914-L964
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L914-L964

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

theorem UnitaryProducts.PaperProof.gap_truncated_factor_count (H : ℝ → 𝕄) (U : ℕ → ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hc : DifferentiableOn ℝ H (Icc (0 : ℝ) 1)) (L : ℝ)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ L * |t - s|)
    (hwidth : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, ∀ i j,
      |(hH s hs).eigenvalues i - (hH s hs).eigenvalues j| ≤ 2)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution (fun t ↦ H (t / T)) (U T) 0 T)
    (P Q : 𝕄) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0)) (hQc : Commute Q (H 1))
    (C : NNReal) {K δ g : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hg : 0 < g)
    (hsmall : δ * g ≤ 1)
    (hcont : ∀ T : ℕ, 0 < T → ‖(1 - Q) * U T T * P‖ ≤ (C : ℝ) / T)
    (hM : (C : ℝ) + cellConstant 2 *
        (‖derivWithin H (Icc (0 : ℝ) 1) 0‖ + ‖derivWithin H (Icc (0 : ℝ) 1) 1‖) +
        (1 / 24 + frameMult 2) * L +
        (cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2) *
          unitSupNorm (derivWithin H (Icc (0 : ℝ) 1)) ^ 2 ≤ K / g) :
    ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ (2 * K + 2) / (δ * g) ∧
      ∀ k : ℕ,
        let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin (d + 1),
          (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
        Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ / (2 * T) →
        ‖(1 - Q) * (unitProduct (fun s ↦ scalarEntryMap (truncBits k) (H s)) T).1 * P‖ ≤ δ := by sorry
