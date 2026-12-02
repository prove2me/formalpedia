-- Prove2me | Theorems.hex_c2.hex_7d.Thm_UnitaryProducts_PaperProof_uniformResidual_profile_bound
-- name    : UnitaryProducts.PaperProof.uniformResidual_profile_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:13.534914+00:00
-- url     : https://prove2.me/theorems/c27d50e5-2b04-547a-b2c5-c44e1b3c4d6c
-- title:
--   Paper Proof: uniform Residual profile bound
-- statement:
--   the proof of Theorem 4.2: the integral-term bound and its exact even residual profile.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L339-L379
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L339-L379

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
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
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace

theorem UnitaryProducts.PaperProof.uniformResidual_profile_bound [NeZero d] {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ}
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w) :
    let Y := uniformCorrectionPiece T N H Hd hH
    let τ := ((N : ℝ) * s - clock (N * s))
    let c₀ := frameBound w-frameBound (w/2)/2
    ‖uniformPieceResidual T N H Y s‖ ≤
      N*(T*M/(N:ℝ)^3)*|(∫ u in (0 : ℝ)..τ, |u|)| +
        N*(T*L/(N:ℝ)^2)*|τ| *(c₀+τ^2/2)*(T*L/(N:ℝ)^2) ∧
    N*(T*M/(N:ℝ)^3)*|(∫ u in (0 : ℝ)..τ, |u|)| +
        N*(T*L/(N:ℝ)^2)*|τ| *(c₀+τ^2/2)*(T*L/(N:ℝ)^2) =
      T/(N:ℝ)^2 * (M*τ^2/2+|τ| *(c₀+τ^2/2)*(T/N)*L^2) := by sorry
