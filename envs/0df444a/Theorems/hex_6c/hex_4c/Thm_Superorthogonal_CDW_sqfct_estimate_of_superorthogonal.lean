-- Prove2me | Theorems.hex_6c.hex_4c.Thm_Superorthogonal_CDW_sqfct_estimate_of_superorthogonal
-- name    : Superorthogonal.CDW.sqfct_estimate_of_superorthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:15:45.536942+00:00
-- url     : https://prove2.me/theorems/6c4c6f0b-c567-54ab-903a-31e5b23d7475
-- title:
--   CDW: sqfct estimate of superorthogonal
-- statement:
--   Theorem 1.1 of Cushman–Demeter–Wu, arXiv:2609.13105v1.
--
--   **Implementation notes:** We include the vacuous case `N = 0`.
--   Note that both sides of the inequality are automatically members of `L^4(μ)`
--   under the given hypotheses so junk values are avoided when `N ≥ 1`.
--   We give an explicit absolute constant `C = 33`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Theorems.lean#L38-L41
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Theorems.lean#L38-L41

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Definitions.hex_6b.hex_d9.Def_LeanSuperorthogonality_Theorems
public import Theorems.hex_82.hex_4b.Thm_Auto_sqfct_estimate_of_superorthogonal

set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
open Superorthogonal
open MeasureTheory Nat Set Complex SchwartzMap Function FourierTransform
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*}
variable {r : ℕ}
open Superorthogonal.CDW

theorem Superorthogonal.CDW.sqfct_estimate_of_superorthogonal {N : ℕ} {f : Fin N → α → ℂ}
    (hf : Superorthogonal μ f) (hf' : ∀ j, MemLp (f j) 4 μ) :
    eLpNorm (∑ j, f j) 4 μ ≤ ENNReal.ofReal (33 * (1 + Real.log N) ^ 2) * eLpNorm (sqfct f) 4 μ := by sorry
