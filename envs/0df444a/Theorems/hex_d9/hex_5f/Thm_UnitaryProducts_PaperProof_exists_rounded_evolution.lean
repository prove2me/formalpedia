-- Prove2me | Theorems.hex_d9.hex_5f.Thm_UnitaryProducts_PaperProof_exists_rounded_evolution
-- name    : UnitaryProducts.PaperProof.exists_rounded_evolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:20:14.874017+00:00
-- url     : https://prove2.me/theorems/d95f69a3-389e-5f0c-9a02-ec7ee58c78a9
-- title:
--   Paper Proof: exists rounded evolution
-- statement:
--   A rounded Hermitian path has an evolution whose final value is the phased unit product.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformTruncation.lean#L38-L53
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformTruncation.lean#L38-L53

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.exists_rounded_evolution {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (K : ℝ → 𝕄) (hK : IsTimeDepHamiltonian K) :
    ∃ V, IsEvolution (fun t ↦ K (sample N (t / T))) V 0 T ∧
      V T = evol (K 1) (T / (2 * N)) *
        (unitProduct (fun s ↦ (T / N) • K s) N).1 * evol (K 0) (-(T / (2 * N))) := by sorry
