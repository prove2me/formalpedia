-- Prove2me | Theorems.hex_5c.hex_a2.Thm_eigvec_diskWeak
-- name    : eigvec_diskWeak
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:27:45.475601+00:00
-- url     : https://prove2.me/theorems/5ca247b3-4cd6-5712-a3e5-17bfb3813ee3
-- title:
--   eigvec disk Weak: eigvec disk Weak
-- statement:
--   Green potentials of eigenvectors are weak solutions on the disk.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1209-L1253
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1209-L1253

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

theorem eigvec_diskWeak (hw : WeightOK a A) {f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ k : ℝ}
    (hT : greenOp hw.meas hw.bound f = μ • f) (hμk : μ * k ^ 2 = 1) :
    DiskWeak (fun η => a η ^ 2) k (greenPotD (fun η => a η * f η)) := by sorry
