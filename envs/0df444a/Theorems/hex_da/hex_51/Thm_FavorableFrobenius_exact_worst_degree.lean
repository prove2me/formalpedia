-- Prove2me | Theorems.hex_da.hex_51.Thm_FavorableFrobenius_exact_worst_degree
-- name    : FavorableFrobenius.exact_worst_degree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:00:49.035334+00:00
-- url     : https://prove2.me/theorems/da516d6e-2508-57aa-b8cd-1c03a18d0a2f
-- title:
--   Exact worst-case favorable Frobenius syntactic degree
-- statement:
--   For every integer D ≥ 2, consider nonzero polynomials f over F₂ in any finite number of variables that vanish at every Boolean point and have ordinary formal total degree at most D. An ordered binary division-free arithmetic formula computes a polynomial together with its Frobenius gate vector: constants map to (c,0), variable xᵢ to (xᵢ,eᵢ), addition adds both entries, and multiplication sends (a,A),(b,B) to (ab,b²A+aB). Its ordinary syntactic degree is zero on constants, one on variables, the maximum at addition, and the sum at multiplication, with no cancellation-based reduction. A representation is favorable when every component of its gate vector is formally divisible by 1+f. The minimum syntactic degree among finite favorable representations is at most 2D−2 for every such f, and this bound is attained by the disjoint-block polynomial (x₀²+x₀)∏ⱼ₌₁^{D−2}aⱼ + (y₀²+y₀)∏ⱼ₌₁^{D−2}cⱼ in 2D−2 distinct variables. Thus the worst value over all finite variable sets is exactly 2D−2; circuit size is unrestricted.
-- source:
--   NOTE:151 and NOTE:148; source commit 949a78f3c5e5ec4d03bcf85d3cab06f24e9f1b3c

import Definitions.hex_13.hex_fc.Def_T69P06FavorableDegree

theorem FavorableFrobenius.exact_worst_degree : FavorableFrobenius.ExactWorstDegreeStatement := by sorry
