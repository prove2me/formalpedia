-- Prove2me | Theorems.hex_5c.hex_b9.Thm_SYK_CLT_GaussianSYK_syk_partition_clt
-- name    : SYK.CLT.GaussianSYK.syk_partition_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:43.415352+00:00
-- url     : https://prove2.me/theorems/5cb90f46-6edf-5b17-afc7-54e085c132a5
-- title:
--   Gaussian SYK: syk partition clt
-- statement:
--   `thm:partition-clt`: conditional on `hFE`, there is a positive radius
--   such that both partition-function CLTs hold for every $0<|\beta|<\beta_q$.
--   The joint theorem also supplies the log-partition CLT at this radius.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Main.lean#L258-L262
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Main.lean#L258-L262

module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_32.hex_ab.Def_SYK_Main
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT SYK.CLT.GaussianSYK
noncomputable section
attribute [instance] Model.fintype Model.decidableEq Model.nonempty
variable {q : ℕ} (S : Model q)

theorem SYK.CLT.GaussianSYK.syk_partition_clt (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧
      ∀ β : ℝ, |β| < βq → β ≠ 0 → PartitionCLTAt S hFE.ℓ β := by sorry
