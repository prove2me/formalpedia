-- Prove2me | Theorems.hex_c2.hex_dc.Thm_UnitaryProducts_PaperProof_sharp_example_computation
-- name    : UnitaryProducts.PaperProof.sharp_example_computation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:10.178897+00:00
-- url     : https://prove2.me/theorems/c2dc44d7-c95e-51dc-920b-ac803bd917f8
-- title:
--   Paper Proof: sharp example computation
-- statement:
--   Computation behind Example 4.3 (`ex:unit-sharp`): the quadratic diagonal
--   Hamiltonian has the stated hypotheses, exponential phases, and exact errors.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitExamples.lean#L71-L145
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitExamples.lean#L71-L145

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.sharp_example_computation (T : ℕ) (hT : 1 ≤ T) :
    let H := sharpFamily
    let Z := Matrix.diagonal ![(1 : ℂ), -1]
    (IsTimeDepHamiltonian H) ∧
    ContDiffOn ℝ 1 H (Icc (0 : ℝ) 1) ∧
    unitSupNorm (derivWithin H (Icc (0 : ℝ) 1)) = 2 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤
        2 * |t - s|) ∧
    (∀ j : ℕ, j ≤ T → ∀ hj : (H (j / T)).IsHermitian, ∀ p q,
      |hj.eigenvalues p - hj.eigenvalues q| ≤ 2) ∧
    (∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, IsEvolution (fun t ↦ H (t / T)) U 0 T) ∧
    (∀ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsEvolution (fun t ↦ H (t / T)) U 0 T →
      U T = evol Z ((T : ℝ) / 3) ∧
      (unitProduct H T).1 = evol Z (∑ j ∈ Finset.range T, ((j : ℝ) / T) ^ 2) ∧
      (unitProduct H T).1 = evol Z (((T : ℝ) - 1) * (2 * T - 1) / (6 * T)) ∧
      evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) =
        evol Z ((T : ℝ) / 3 + 1 / (6 * T)) ∧
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ =
        2 * Real.sin (1 / (12 * T)) ∧
      ‖(unitProduct H T).1 - U T‖ = 2 * Real.sin (1 / 4 - 1 / (12 * T))) := by sorry
