-- Prove2me | Theorems.hex_ad.hex_04.Thm_UnitaryProducts_PaperProof_thm_clocks
-- name    : UnitaryProducts.PaperProof.thm_clocks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:36:37.351544+00:00
-- url     : https://prove2.me/theorems/ad045abe-246b-520c-b86e-3190036f3573
-- title:
--   Paper Proof: thm clocks
-- statement:
--   **Theorem 4.2** (`thm:clocks`): the comparison with the
--   entrywise multiplier of Definition 4.1 and constants of Appendix B.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L104-L120
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L104-L120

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

theorem UnitaryProducts.PaperProof.thm_clocks [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H) {L w : ℝ}
    (hder : HasLipschitzDerivative H Hd L) (hw : w < 2 * π)
    (hwidth : HasSampleWidth H T w) :
    let c₀ := cellConstant w
    let c₁ := c₀ / 4 + 1 / 64
    let Δ := paperClockJump H Hd T
    ‖roundedEvolution H T T - evolution H T T‖ ≤
      (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) +
        L / 24 + c₁ * unitSupNorm Hd ^ 2) + ∑ j ∈ Finset.Icc 1 T, ‖Δ j‖ := by sorry
