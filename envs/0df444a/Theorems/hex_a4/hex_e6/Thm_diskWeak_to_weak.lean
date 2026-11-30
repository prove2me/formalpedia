-- Prove2me | Theorems.hex_a4.hex_e6.Thm_diskWeak_to_weak
-- name    : diskWeak_to_weak
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:28:10.890375+00:00
-- url     : https://prove2.me/theorems/a4e69ebd-321d-528a-849c-cc5868d54123
-- title:
--   disk Weak to weak: disk Weak to weak
-- statement:
--   Transport of weak solutions from the disk to `G(𝔻)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1258-L1283
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1258-L1283

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
variable {R0 : ℝ} {G : ℂ → ℂ}

theorem diskWeak_to_weak (hR0 : 1 < R0) (hG : DifferentiableOn ℂ G (ball 0 R0))
    (hinj : InjOn G (ball 0 R0)) {k : ℝ} {v : ℂ → ℝ} (hv : DiskWeak (confWeight G) k v)
    {g : ℂ → ℂ} (hgG : ∀ z ∈ ball (0 : ℂ) R0, g (G z) = z) :
    WeakDirichletHelmholtz G 1 k (fun z => v (g z)) := by sorry
