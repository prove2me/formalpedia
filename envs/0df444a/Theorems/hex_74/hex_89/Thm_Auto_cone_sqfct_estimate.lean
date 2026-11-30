-- Prove2me | Theorems.hex_74.hex_89.Thm_Auto_cone_sqfct_estimate
-- name    : Auto.cone_sqfct_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:55:08.313989+00:00
-- url     : https://prove2.me/theorems/748900f0-0337-5c88-8e4e-4bee9a135e4c
-- title:
--   Auto: cone sqfct estimate
-- statement:
--   Theorem 1.4 of Cushman–Demeter–Wu, in the `eLpNorm` formulation of
--   `Superorthogonal.CDW.cone_sqfct_estimate`, with explicit constant `46` and including
--   the trivial cases `N = 0,1`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L411-L446
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L411-L446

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
open FourierTransform SchwartzMap LineDeriv

theorem Auto.cone_sqfct_estimate {N : ℕ}
    {f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)}
    (hf : ∀ j, Function.support (fourier (f j)) ⊆ Superorthogonal.CDW.conic_sector j) :
    eLpNorm (∑ j, f j) 4 volume ≤
      ENNReal.ofReal (46 * (1 + Real.log N) ^ ((1 : ℝ) / 4)) *
        eLpNorm (Superorthogonal.sqfct (fun j x ↦ f j x)) 4 volume := by sorry
