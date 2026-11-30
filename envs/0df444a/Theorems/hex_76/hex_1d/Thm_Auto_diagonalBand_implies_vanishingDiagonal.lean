-- Prove2me | Theorems.hex_76.hex_1d.Thm_Auto_diagonalBand_implies_vanishingDiagonal
-- name    : Auto.diagonalBand_implies_vanishingDiagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:10.59146+00:00
-- url     : https://prove2.me/theorems/761d1475-1c81-5999-8f4f-1456c27e7c42
-- title:
--   Auto: diagonal Band implies vanishing Diagonal
-- statement:
--   **Proposition.**
--
--   Let $k\in\mathbb{N}$ with $1\le k\le n-1$ and $C\in [1,\infty)$.
--   If $\mathrm{DiagonalBand}(k,C)$ holds, then $\mathrm{VanishingDiagonal}(k,C)$ holds.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L3049-L3055
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L3049-L3055

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.diagonalBand_implies_vanishingDiagonal {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C) :
    DiagonalBand n k C hk hkn hC → VanishingDiagonal n k C hk (by omega) hC := by sorry
