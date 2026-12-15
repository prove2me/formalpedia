-- Prove2me | Theorems.hex_51.hex_4e.Thm_YangMills_SpectralAudit_PVM_diagonalLaplace_le_of_no_low_mass
-- name    : YangMills.SpectralAudit.PVM.diagonalLaplace_le_of_no_low_mass
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:52:23.739487+00:00
-- url     : https://prove2.me/theorems/514e1755-d359-584a-b2b7-fc7b379aaf75
-- title:
--   A null low-energy interval gives a Laplace upper exponential bound
-- statement:
--   For a finite nonnegative-energy measure with no mass in $(0,m)$ and no atom at zero, the Laplace diagonal at time $t\ge0$ is at most its total mass times $e^{-tm}$. The hypotheses at zero are explicit, so the bounded estimate does not fail on a vacuum atom.
-- source:
--   Direct development, results/yang-mills-spectral/DenseDiagonal.lean, declaration YangMills.SpectralAudit.PVM.diagonalLaplace_le_of_no_low_mass, lines 104-132; independently checked natural-language/source audits and exact Lean verification.

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem YangMills.SpectralAudit.PVM.diagonalLaplace_le_of_no_low_mass
    {ν : Measure ℝ} [IsFiniteMeasure ν] {t m : ℝ}
    (ht : 0 ≤ t) (_hm : 0 ≤ m) (hneg : ν (Iio 0) = 0) (hlow : ν (Ioo 0 m) = 0) (hzero : ν {0} = 0) :
    diagonalLaplace ν t ≤ ν.real univ * Real.exp (-t * m) := by sorry
