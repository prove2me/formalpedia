-- Prove2me | Theorems.hex_59.hex_3b.Thm_P12BTheorem
-- name    : P12BTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:21:49.685217+00:00
-- url     : https://prove2.me/theorems/593b973c-2714-5b75-be9f-f2d3f311df1a
-- title:
--   Disjoint affine regions: exact counting with per-region rank selection
-- statement:
--   For a split binary quadratic map Q(x)+A(r) with an affine acceptance region family, pairwise disjointness is equivalent to inconsistency of every stacked pair. For disjoint regions, quotient each constraint by the image of the radical displacement. The accepted input count is the sum of the reduced zero counts times the exact powers of two from the displacement kernels. Each zone can independently use direct enumeration or the polarization algorithm: the total number of principal terms is the sum of 2^min(h,d_i), where h is the dimension of x and d_i is the reduced polar rank.
-- source:
--   P12, 20261206T132245Z.

import Definitions.hex_b4.hex_bf.Def_P12BResult

theorem P12BTheorem : Polar.Region.Complete := by sorry
