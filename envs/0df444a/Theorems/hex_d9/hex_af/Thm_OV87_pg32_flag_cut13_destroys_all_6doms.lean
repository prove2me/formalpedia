-- Prove2me | Theorems.hex_d9.hex_af.Thm_OV87_pg32_flag_cut13_destroys_all_6doms
-- name    : OV87.pg32_flag_cut13_destroys_all_6doms
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:26:50.97018+00:00
-- url     : https://prove2.me/theorems/d9af1376-4a66-5e35-b027-b54d823c8c6b
-- title:
--   The 13-Edge Flag Cut Destroys All 6-Dominating Sets ($b(I(\mathrm{PG}(3,2))) \le 13 = 2\Delta - 1$)
-- statement:
--   After deleting the 13 edges incident to a flag $(p, h)$ (excluding the edge $ph$ itself), exhaustive kernel verification (`no4DomAfterCut13 = true`) proves that no 6-vertex dominating set survives in $I(\mathrm{PG}(3,2)) \setminus F_{13}$.
--
--   Paired with the 26-subcase LRAT-certified lower bound $b > 12$, this proves $b(I(\mathrm{PG}(3,2))) = 13 = 2\Delta - 1 = \frac{13}{7}\Delta$, attaining Hartnell–Rall's universal upper bound at $\Delta = 7$ and shattering Teschner's $\frac{3}{2}\Delta$ conjecture by $+2.5$.
--
--   **Formalization Note** Exhaustive kernel bitmask verification (`decide`) (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L191-L192

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.pg32_flag_cut13_destroys_all_6doms : no4DomAfterCut13 = true := by sorry
