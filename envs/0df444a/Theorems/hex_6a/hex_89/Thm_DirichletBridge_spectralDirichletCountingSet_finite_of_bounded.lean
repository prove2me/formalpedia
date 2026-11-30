-- Prove2me | Theorems.hex_6a.hex_89.Thm_DirichletBridge_spectralDirichletCountingSet_finite_of_bounded
-- name    : DirichletBridge.spectralDirichletCountingSet_finite_of_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:37:05.635712+00:00
-- url     : https://prove2.me/theorems/6a895f5c-7e8e-54e4-bb31-9309d3e7dd10
-- title:
--   Dirichlet Bridge: spectral Dirichlet Counting Set finite of bounded
-- statement:
--   Spectral counting is finite on every bounded nonempty open domain,
--   independently of the Pólya inequality or simple connectivity.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6813-L6822
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6813-L6822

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
open DirichletBridge
open MeasureTheory Set Filter
open scoped Topology

theorem DirichletBridge.spectralDirichletCountingSet_finite_of_bounded (Ω : Set ℂ)
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (E : ℝ) :
    (countingSet (spectralDirichletEigenvalue Ω hbdd) E).Finite := by sorry
