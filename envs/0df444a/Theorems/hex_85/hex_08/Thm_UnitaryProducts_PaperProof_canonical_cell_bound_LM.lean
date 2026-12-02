-- Prove2me | Theorems.hex_85.hex_08.Thm_UnitaryProducts_PaperProof_canonical_cell_bound_LM
-- name    : UnitaryProducts.PaperProof.canonical_cell_bound_LM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:14:03.30856+00:00
-- url     : https://prove2.me/theorems/8508ef88-00be-52d7-a917-221e554426e9
-- title:
--   Paper Proof: canonical cell bound LM
-- statement:
--   The closed residual and boundary estimates give the comparison on unit cells.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CanonicalCell.lean#L116-L137
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CanonicalCell.lean#L116-L137

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.canonical_cell_bound_LM [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd U V : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M w : ℝ} (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    (hw : w < 2 * π) (hwidth : AllSampleWidth T T H hH w)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) :
    let c₀ := frameBound w - frameBound (w / 2) / 2
    let c₁ := c₀ / 4 + 1 / 64
    let Yb := fun s ↦ frameOp (H s) (Hd s)
    let sigma := ∑ j ∈ Finset.range T,
      ‖Yb (((j : ℝ) + 1) / T) - Yb ((j : ℝ) / T)‖
    ‖V T - U T‖ ≤ (1 / T : ℝ) * (2 * c₀ * L + M / 24 + c₁ * L ^ 2 + sigma) := by sorry
