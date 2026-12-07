-- Prove2me | Theorems.hex_8d.hex_fa.Thm_OV87_pg32_all_35_lines_dominate_B
-- name    : OV87.pg32_all_35_lines_dominate_B
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:26:03.912087+00:00
-- url     : https://prove2.me/theorems/8dfad769-4c6b-5bc6-b3ed-0e5d212cff0b
-- title:
--   All 35 Projective Lines of $\mathrm{PG}(3,2)$ Dominate Every Hyperplane
-- statement:
--   Every projective line $\ell = \{p_1, p_2, p_3\}$ among the 35 lines of $\mathrm{PG}(3,2)$ meets all 15 hyperplanes (`(incMask p1 ||| incMask p2 ||| incMask p3) == full15`).\n\n**Formalization Note** Exhaustive check over all 35 lines (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L91-L94

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.pg32_all_35_lines_dominate_B :
    projLines.all (fun x =>
      (incMask x.1 ||| incMask x.2.1 ||| incMask x.2.2) == full15) = true := by sorry
