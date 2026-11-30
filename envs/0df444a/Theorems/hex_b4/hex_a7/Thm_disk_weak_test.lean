-- Prove2me | Theorems.hex_b4.hex_a7.Thm_disk_weak_test
-- name    : disk_weak_test
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:05.809233+00:00
-- url     : https://prove2.me/theorems/b4a7b179-873f-5200-a639-69bdda7976be
-- title:
--   disk weak test: disk weak test
-- statement:
--   Testing the weak equation against Green potentials.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6539-L6588
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6539-L6588

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate

theorem disk_weak_test {ρw : ℂ → ℝ} {k : ℝ} {v f : ℂ → ℝ}
    (hv : MemLp v 2 (volume.restrict (ball 0 1))) (hw : DiskWeak ρw k v)
    (hf : MemLp f 2 (volume.restrict (ball 0 1))) (hfm : StronglyMeasurable f)
    (hfe : f =ᵐ[volume.restrict (ball 0 1)] fun z => k ^ 2 * ρw z * v z)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 1) :
    ∫ z in ball (0 : ℂ) 1, v z * χ z = ∫ z in ball (0 : ℂ) 1, χ z * greenPotD f z := by sorry
