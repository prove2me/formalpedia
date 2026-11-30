-- Prove2me | Theorems.hex_58.hex_d4.Thm_main__58d400
-- name    : main
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:45:11.4352+00:00
-- url     : https://prove2.me/theorems/58d400f7-4147-4c46-8993-434440ba6bcd
-- title:
--   main: main
-- statement:
--   Strict Dirichlet Pólya for the ordered eigenvalues of the actual gradient-form
--   Dirichlet operator. The spectral definition is independent of the original min-max.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8584-L8588
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8584-L8588

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
noncomputable section
noncomputable section

theorem main (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) (j : ℕ) (hj : 1 ≤ j) :
    4 * Real.pi * j < (MeasureTheory.volume Ω).toReal *
      DirichletBridge.spectralDirichletEigenvalue Ω hbdd j := by sorry
