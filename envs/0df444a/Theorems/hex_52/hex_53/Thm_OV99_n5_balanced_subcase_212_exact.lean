-- Prove2me | Theorems.hex_52.hex_53.Thm_OV99_n5_balanced_subcase_212_exact
-- name    : OV99.n5_balanced_subcase_212_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:54:05.947871+00:00
-- url     : https://prove2.me/theorems/5253c72e-a921-5369-8cfa-272791bfa1d9
-- title:
--   N5 balanced subcase 212 exact: Theorem 23 (Theorem 3.2 Subcase (2,1,2) Exact Rational SOS Certificate):
-- statement:
--   Theorem 23 (Theorem 3.2 Subcase (2,1,2) Exact Rational SOS Certificate):
--       For any rational m = p / q with m^2 < 24 (i.e. p^2 < 24 q^2, q > 0),
--       clearing denominators of (6/(24 - m^2) + 12*(48 - (15 - m^2/2))/(576 - 24*(15 - m^2/2) + ((3*m^2-60)/8)^2) - 17/10):
--         Numerator = 3 * (p^2 - 4*q^2)^2 * (17*p^2 + 132*q^2) >= 0,
--         Denominator = 10 * (24*q^2 - p^2) * (3*p^4 + 136*p^2*q^2 + 5808*q^4) > 0,
--       with exact equality iff p^2 = 4*q^2 (i.e. m = +-2, the regular triangular bipyramid!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV99.n5_balanced_subcase_212_exact` from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L2253-L2319

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.n5_balanced_subcase_212_exact (p q : Int) (hq : 0 < q) (hdom : p * p < 24 * (q * q)) :
    let m2 := p * p
    let q2 := q * q
    let d1 := 24 * q2 - m2
    let d2 := 3 * m2 * m2 + 136 * m2 * q2 + 5808 * q2 * q2
    -- Pure polynomial identity in (m2, q2) without any division:
    10 * (6 * q2 * d2 + 128 * (66 * q2 + m2) * q2 * d1) - 17 * d1 * d2 =
      3 * (m2 - 4 * q2) * (m2 - 4 * q2) * (17 * m2 + 132 * q2) ∧
    0 < d1 ∧ 0 < d2 ∧
    0 ≤ 3 * (m2 - 4 * q2) * (m2 - 4 * q2) * (17 * m2 + 132 * q2) ∧
    (3 * (m2 - 4 * q2) * (m2 - 4 * q2) * (17 * m2 + 132 * q2) = 0 ↔ m2 = 4 * q2) := by sorry
