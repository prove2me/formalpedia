-- Prove2me | Theorems.hex_96.hex_92.Thm_Esgk_ShellBalance_Valid_distance_bound
-- name    : Esgk.ShellBalance.Valid.distance_bound
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:43:55.277935+00:00
-- url     : https://prove2.me/theorems/9692e596-121c-50fc-af9f-f23aafb1fad6
-- title:
--   From weighted shells to a planar distinct-distance bound
-- statement:
--   Assume the weights pass the global symmetry, cancellation and monotonicity checks and admit a checked row for each of the nine center cells and 180 distance bins. For any $n\ge 2$ distinct planar points with no three collinear and no four cocircular, the number $D$ of distinct positive distances satisfies $D>0.37542601n-1/3$. For $n\ge 608$ it also satisfies $D>3n/8+(n-608)/2350$.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Lean declaration Esgk.ShellBalance.Valid.distance_bound.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_cd.hex_d0.Def_Esgk_ShellCheck
import Definitions.hex_17.hex_3e.Def_Esgk_Energy

theorem Esgk.ShellBalance.Valid.distance_bound {w : Esgk.ShellBalance.Weights} (hw : Esgk.ShellBalance.Valid w)
    {n : ℕ} {p : Esgk.Config n} (hp : Function.Injective p)
    (hgp : EuclideanGeometry.InGeneralPosition (Esgk.Config.toFinset p)) (hn : 2 ≤ n) :
    37542601 / 100000000 * (n : ℝ) - 1 / 3 < (Esgk.NumDistances p : ℝ) ∧
    (608 ≤ (n : ℝ) → 3 / 8 * (n : ℝ) + (n - 608 : ℝ) / 2350 < (Esgk.NumDistances p : ℝ)) := by sorry
