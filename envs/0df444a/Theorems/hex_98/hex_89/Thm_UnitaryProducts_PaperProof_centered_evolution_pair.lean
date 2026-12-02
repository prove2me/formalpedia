-- Prove2me | Theorems.hex_98.hex_89.Thm_UnitaryProducts_PaperProof_centered_evolution_pair
-- name    : UnitaryProducts.PaperProof.centered_evolution_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:25:03.247283+00:00
-- url     : https://prove2.me/theorems/98894a04-153f-5212-8f6a-ac4aabfbf54b
-- title:
--   Paper Proof: centered evolution pair
-- statement:
--   Subtracting `b*s` from the path leaves the terminal distance of the
--   continuous and rounded evolutions unchanged.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L399-L437
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L399-L437

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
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

theorem UnitaryProducts.PaperProof.centered_evolution_pair {H U V : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) (b : ℝ) :
    ∃ Ub Vb : ℝ → 𝕄,
      IsEvolution (fun t ↦ H (t / T) - (b * (t / T)) • (1 : 𝕄)) Ub 0 T ∧
      IsEvolution (fun t ↦ H (sample T (t / T)) -
        (b * sample T (t / T)) • (1 : 𝕄)) Vb 0 T ∧
      ‖Vb T - Ub T‖ = ‖V T - U T‖ ∧
      ∀ t, Vb t = Complex.exp (((b / T *
        ∫ u in (0 : ℝ)..t, (UnitStepsProse.clock u : ℝ) : ℝ) : ℂ) * I) • V t := by sorry
