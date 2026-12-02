-- Prove2me | Theorems.hex_95.hex_16.Thm_UnitaryProducts_Prose_unit_step_leakage_isBigO
-- name    : UnitaryProducts.Prose.unit_step_leakage_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:33:52.54647+00:00
-- url     : https://prove2.me/theorems/951697e7-d7b3-58f5-aff2-76afb82f46af
-- title:
--   Prose: unit step leakage is Big O
-- statement:
--   Section 1: any continuous leakage bound `C/T`, including the cited JRS
--   bound, transfers to the unit-step product with a constant independent of `T`.
--   The conclusion is the stated asymptotic first-order rate.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L224-L261
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L224-L261

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.unit_step_leakage_isBigO [NeZero d]
    (H : ℝ → 𝕄) (U : ℕ → ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hd : DifferentiableOn ℝ H (Icc (0 : ℝ) 1)) (h w C : ℝ)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ h * |t - s|)
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution (fun t ↦ H (t / T)) (U T) 0 T)
    (P Q : 𝕄) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0)) (hQc : Commute Q (H 1))
    (hC : ∀ T : ℕ, 0 < T → ‖(1 - Q) * U T T * P‖ ≤ C / T) :
    Asymptotics.IsBigO atTop (fun T : ℕ ↦ ‖(1 - Q) * (unitProduct H T).1 * P‖)
      (fun T : ℕ ↦ (1 : ℝ) / T) := by sorry
