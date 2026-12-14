-- Prove2me | Theorems.hex_81.hex_08.Thm_Esgk_distinctDistances_shell_bounds
-- name    : Esgk.distinctDistances_shell_bounds
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:52:52.778563+00:00
-- url     : https://prove2.me/theorems/810869b5-df0b-5c9e-8022-9b9ec1682cda
-- title:
--   More than $3n/8$ distinct distances in general position for $n>600$
-- statement:
--   Let $S$ be a set of $n\ge 2$ points in the Euclidean plane with no three collinear and no four on a circle. Write $D$ for the number of distinct positive distances determined by pairs of points in $S$. Then
--
--   $$D>\frac{37542601}{100000000}n-\frac13.$$
--
--   We also have $D>3n/8$ for every $n>600$. For $n\ge608$ the additional estimate
--
--   $$D>\frac{3n}{8}+\frac{n-608}{2350}$$
--
--   holds.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Main theorem and finite-size corollary. Lean declaration Esgk.distinctDistances_shell_bounds. Erdős Problem 98, https://www.erdosproblems.com/98.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_52.hex_83.Def_Esgk_Foundation

open EuclideanGeometry Esgk

theorem Esgk.distinctDistances_shell_bounds (S : Finset Point) (hgp : InGeneralPosition S)
    (hn : 2 ≤ S.card) :
    37542601 / 100000000 * (S.card : ℝ) - 1 / 3 < (distinctDistances S : ℝ) ∧
    (600 < S.card → 3 / 8 * (S.card : ℝ) < (distinctDistances S : ℝ)) ∧
    (608 ≤ S.card → 3 / 8 * (S.card : ℝ) + (S.card - 608 : ℝ) / 2350 <
      (distinctDistances S : ℝ)) := by sorry
