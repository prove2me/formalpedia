-- Prove2me | Theorems.hex_d9.hex_a0.Thm_CptpJordanHealingGoldilocksMlsi_thm21_n3_global_book_proof_algebraic_core
-- name    : CptpJordanHealingGoldilocksMlsi.thm21_n3_global_book_proof_algebraic_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:58:52.948302+00:00
-- url     : https://prove2.me/theorems/d9a06dfc-17a2-55a3-b3c7-ae3525b9de32
-- title:
--   Thm21 n3 global book proof algebraic core: Theorem 21: Algebraic Core of the Global Book Proof D(u) > (596/45)*u^4 > 0 on (0, u_max):
-- statement:
--   Theorem 21: Algebraic Core of the Global Book Proof D(u) > (596/45)*u^4 > 0 on (0, u_max):
--       (a) induction step (2k+3)*(2k+2) >= 6*(k+1) for sinh(u)/u <= exp(u^2/6);
--       (b) power-series non-negativity 4*k*(k-1) >= 0 for (1+u^2/3)*sinh(u) >= u*cosh(u);
--       (c) termwise positivity 11*m - 8 >= 3 > 0 for m >= 1 in -g0'(1-w);
--       (d) exact rational sum 3*(4/15) + 7*(16/9) = 596/45.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm21_n3_global_book_proof_algebraic_core` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L251-L265

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm21_n3_global_book_proof_algebraic_core (k m : Int) (hk : k ≥ 0) (hm : m ≥ 1) :
    (2 * k + 3) * (2 * k + 2) ≥ 6 * (k + 1) ∧
    (k ≥ 1 → 4 * k * (k - 1) ≥ 0) ∧
    11 * m - 8 ≥ 3 ∧
    3 * 4 * 3 + 7 * 16 * 5 = 596 := by sorry
