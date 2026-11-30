-- Prove2me | Theorems.hex_82.hex_4b.Thm_Auto_sqfct_estimate_of_superorthogonal
-- name    : Auto.sqfct_estimate_of_superorthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:53:12.3679+00:00
-- url     : https://prove2.me/theorems/824b0ec9-c612-50c6-b828-4c653b8351c2
-- title:
--   Auto: sqfct estimate of superorthogonal
-- statement:
--   Theorem 1.1 of Cushman–Demeter–Wu, in the `eLpNorm` formulation of
--   `Superorthogonal.CDW.sqfct_estimate_of_superorthogonal`: the reverse square-function
--   estimate with constant `33 * (1 + log N)^2`, including `N = 0`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L41-L67
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L41-L67

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]

theorem Auto.sqfct_estimate_of_superorthogonal (μ : Measure α) {N : ℕ}
    {f : Fin N → α → ℂ} (hf : Superorthogonal.CDW.Superorthogonal μ f)
    (hf' : ∀ j, MemLp (f j) 4 μ) :
    eLpNorm (∑ j, f j) 4 μ ≤
      ENNReal.ofReal (33 * (1 + Real.log N) ^ 2) *
        eLpNorm (Superorthogonal.sqfct f) 4 μ := by sorry
