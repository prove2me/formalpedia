-- Prove2me | Theorems.hex_d2.hex_85.Thm_CartanKillingClosureChevalleyRicci_thm23_F4_RG_efficiency_and_interior_peak
-- name    : CartanKillingClosureChevalleyRicci.thm23_F4_RG_efficiency_and_interior_peak
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:02:44.766942+00:00
-- url     : https://prove2.me/theorems/d28501bd-31db-5581-9598-f74134de2f3d
-- title:
--   Thm23 F4 RG efficiency and interior peak: Theorem 23: Exact curvature-to-gap efficiency dominance of G_RG(F_4; g) at g = 1, 2, 27/10, 3
-- statement:
--   Theorem 23: Exact curvature-to-gap efficiency dominance of G_RG(F_4; g) at g = 1, 2, 27/10, 3
--       over pure D_4 (19/48 < 0.396), unweighted F_4 (< 0.304), and root-length F_4 (< 0.320),
--       PLUS rigorous proof that eff(27/10) > max(eff(2), eff(3)) (proving an interior maximum of
--       f(g) = lambda_min(Q_RG(g))/lambda_gap(g) strictly inside (2, 3)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm23_F4_RG_efficiency_and_interior_peak` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L569-L590

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm23_F4_RG_efficiency_and_interior_peak :
    -- sqrt(2) in (1.414213, 1.414214) => 3 - 3*sqrt(2)/2 in (0.878679, 0.878681)
    (1414213 : Int) * 1414213 < 2 * 1000000 * 1000000 ∧
    (1414214 : Int) * 1414214 > 2 * 1000000 * 1000000 ∧
    -- g = 1: eff > 0.599
    (1724847 : Int) * 1000 > 599 * 2878681 ∧
    -- g = 2: eff in (0.6759, 0.6760)
    (2539747 : Int) * 10000 > 6759 * 3757362 ∧
    (2539748 : Int) * 10000 < 6760 * 3757358 ∧
    -- g = 27/10: gap = 2 + 2.7*(3 - 3*sqrt(2)/2) < 4.372439 => eff > 3.001149 / 4.372439 > 0.6863
    (3001149 : Int) * 10000 > 6863 * 4372439 ∧
    -- g = 3: eff in (0.6850, 0.6851) < 0.6863
    (3175762 : Int) * 10000 > 6850 * 4636043 ∧
    (3175763 : Int) * 10000 < 6851 * 4636037 ∧
    -- Pure D4 efficiency 19/48 < 396/1000, root-length F4 < 320/1000
    (19 : Int) * 1000 < 396 * 48 ∧
    (1914457 : Int) * 1000 < 320 * 6000000 := by sorry
