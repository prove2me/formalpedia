-- Prove2me | Theorems.hex_4c.hex_62.Thm_UnitaryProducts_PaperProof_thm_unit_steps_endpoint_max
-- name    : UnitaryProducts.PaperProof.thm_unit_steps_endpoint_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:36:49.33215+00:00
-- url     : https://prove2.me/theorems/4c62b73e-f87b-5046-9c79-bc5b0a8fce60
-- title:
--   Paper Proof: thm unit steps endpoint max
-- statement:
--   Closed-bound auxiliary for the unit-step comparison: the two-line inequality chain for every
--   odd entry map,
--   with the attained scalar-centered derivative minimum and its least Lipschitz constant.
--   The proof centers the path, applies both clauses of the canonical cell Lemma A.1,
--   and adds Duhamel's error on exactly the `T` samples in the product.
--   In positive dimension, equal eigenvalue indices in the sampled width bound imply `0 ≤ w`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L305-L428
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L305-L428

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

theorem UnitaryProducts.PaperProof.thm_unit_steps_endpoint_max (w : ℝ) (hw : w < 2 * π) :
    let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    ∃ c₀ c₁ : ℝ,
    (c₀ = Nf w - Nf (w / 2) / 2 ∧ c₁ = c₀ / 4 + 1 / 64) ∧
    ∀ (H U : ℝ → 𝕄) (T : ℕ) (_ : 0 < T)
      (hH : IsTimeDepHamiltonian H)
      (_ : ContDiffOn ℝ 1 H (Icc (0 : ℝ) 1))
      (_ : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ M * |t - s|)
      (_ : ∀ j : ℕ, ∀ hjN : j ≤ T, ∀ p q,
        |(hH _ (walkCubic_sample hjN)).eigenvalues p -
          (hH _ (walkCubic_sample hjN)).eigenvalues q| ≤ w)
      (_ : IsEvolution (fun t ↦ H (t / T)) U 0 T)
      (F : ℝ → ℝ) (_ : ∀ x, F (-x) = -F x),
      let A := fun s ↦ scalarEntryMap F (H s)
      let ε := ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖
      let Hd := derivWithin H (Icc (0 : ℝ) 1)
      let Yb : ℝ → 𝕄 := fun s ↦ frameOp (H s) (Hd s)
      let J := ∑ j ∈ Finset.range T, ‖Yb (((j : ℝ) + 1) / T) - Yb ((j : ℝ) / T)‖
      let L := unitCenteredNorm Hd
      let M := unitLip Hd
      ∀ bstar : ℝ, unitSupNorm (fun s ↦ Hd s - bstar • (1 : 𝕄)) = L →
      let Lbar := (‖Hd 0 - bstar • (1 : 𝕄)‖ + ‖Hd 1 - bstar • (1 : 𝕄)‖) / 2
      ‖UnitaryProducts.evol (H 1) (1 / 2) * (unitProduct A T).1 *
        UnitaryProducts.evol (H 0) (-(1 / 2)) - U T‖ ≤
        (1 / T : ℝ) * (2 * c₀ * Lbar + (1 / 24) * M + c₁ * L ^ 2 + J) + ε ∧
      (1 / T : ℝ) * (2 * c₀ * Lbar + (1 / 24) * M + c₁ * L ^ 2 + J) + ε ≤
        (1 / T : ℝ) * (2 * c₀ * Lbar + (1 / 24 + Nf w) * M +
          (c₁ + 2 * deriv Nf w) * L ^ 2) + ε := by sorry
