-- Prove2me | Theorems.hex_63.hex_11.Thm_DiskNice_setIntegral_lin3
-- name    : DiskNice.setIntegral_lin3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:56.785323+00:00
-- url     : https://prove2.me/theorems/6311f7ca-6296-46c7-a30a-7000c5bfc98f
-- title:
--   Disk Nice: set Integral lin3
-- statement:
--   The Disk Nice construction uses the set Integral lin3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8137-L8143
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8137-L8143

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}

theorem DiskNice.setIntegral_lin3 {f g h : ℂ → ℝ} {s : Set ℂ} (hf : IntegrableOn f s)
    (hg : IntegrableOn g s) (hh : IntegrableOn h s) (a b : ℝ) :
    ∫ z in s, (f z + a * g z + b * h z) = (∫ z in s, f z) + a * (∫ z in s, g z) +
      b * ∫ z in s, h z := by sorry
