-- Prove2me | Theorems.hex_94.hex_ff.Thm_UnitaryProducts_PaperProof_frame_unit
-- name    : UnitaryProducts.PaperProof.frame_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:05.628904+00:00
-- url     : https://prove2.me/theorems/94ff90cc-05b0-5cb6-9681-da4c431e20ff
-- title:
--   Paper Proof: frame unit
-- statement:
--   the rotating-frame estimate specialized to the centered unit-step frame integral:
--   the literal centered frame integral bounds the
--   phase-corrected unit-step product, for every real centering scalar. No smoothness
--   or width hypothesis is needed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FrameUnitSteps.lean#L55-L100
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FrameUnitSteps.lean#L55-L100

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frame_unit {H U V : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hHr : IsRegulated H 0 1)
    (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) (b : ℝ) :
    |‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ -
        ‖centeredUnitFrameIntegral H V T b T‖| ≤
      ∫ t in (0 : ℝ)..T,
        ‖deriv (centeredUnitFrameIntegral H V T b) t * centeredUnitFrameIntegral H V T b t‖ := by sorry
