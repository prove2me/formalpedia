-- Prove2me | Theorems.hex_a1.hex_60.Thm_UnitaryProducts_PaperProof_unit_steps_uncentred
-- name    : UnitaryProducts.PaperProof.unit_steps_uncentred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:35:00.977583+00:00
-- url     : https://prove2.me/theorems/a1602bd2-ab27-5c55-a76e-f0c2e2092a24
-- title:
--   Paper Proof: unit steps uncentred
-- statement:
--   Theorem 4.2: apply the comparison identity, bound the boundary terms,
--   then integrate the residual profile by its three even cell moments.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CanonicalCell.lean#L176-L212
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CanonicalCell.lean#L176-L212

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

theorem UnitaryProducts.PaperProof.unit_steps_uncentred [NeZero d] {T : ℕ} (hT : 0 < T)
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
    ‖V T - U T‖ ≤ (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) + M / 24 + c₁ * L ^ 2 + sigma) := by sorry
