-- Prove2me | Theorems.hex_aa.hex_49.Thm_UnitaryProducts_PaperProof_ex_unit_transfer_chain
-- name    : UnitaryProducts.PaperProof.ex_unit_transfer_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:12.817185+00:00
-- url     : https://prove2.me/theorems/aa49ee46-bbde-5bd7-a699-a4141b55c023
-- title:
--   Paper Proof: ex unit transfer chain
-- statement:
--   The intermediate transfer chain in the proof of Example 4.5: commuting
--   endpoint phases, the product-error split, and both half-budget estimates. The
--   rounded evolution at the terminal time is written using its endpoint identity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L808-L855
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L808-L855

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.ex_unit_transfer_chain [NeZero d] (w : ℝ)
   (hw : w < 2 * π)
   (H U : ℝ → 𝕄)
   (T k : ℕ)
   (hT1 : 0 < T)
    (hH : IsTimeDepHamiltonian H)
   (hc : DifferentiableOn ℝ H (Icc (0 : ℝ) 1))
    (h : ℝ)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ h * |t - s|)
    (hdiff : ∀ j : ℕ, ∀ hjT : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hjT)).eigenvalues p -
        (hH _ (walkCubic_sample hjT)).eigenvalues q| ≤ w)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (P Q : 𝕄)
   (hP : IsStarProjection P)
   (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0))
   (hQc : Commute Q (H 1))
    (C : NNReal) (δ : ℝ)
   (hδ : 0 < δ)
   (hcont : ‖(1 - Q) * U T * P‖ ≤ (C : ℝ) / T) :
    let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
    let W := (unitProduct (fun s ↦ scalarEntryMap (truncBits k) (H s)) T).1
    let Z := evol (H 1) (1 / 2) * W * evol (H 0) (-(1 / 2))
    let V_T := evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))
    2 * ((C : ℝ) + hamiltonianEnergy w h H) / δ ≤ T →
      Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ / (2 * T) →
      (‖(1 - Q) * W * P‖ ≤ (C : ℝ) / T + ‖Z - U T‖) ∧
      ((C : ℝ) / T + ‖Z - U T‖ ≤
        (C : ℝ) / T + ‖W - (unitProduct H T).1‖ + ‖V_T - U T‖) ∧
      ((C : ℝ) / T + ‖W - (unitProduct H T).1‖ + ‖V_T - U T‖ ≤
        ((C : ℝ) + hamiltonianEnergy w h H) / T + T * (Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹)) ∧
      (((C : ℝ) + hamiltonianEnergy w h H) / T +
        T * (Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) ≤ δ / 2 + δ / 2) ∧
      δ / 2 + δ / 2 = δ := by sorry
