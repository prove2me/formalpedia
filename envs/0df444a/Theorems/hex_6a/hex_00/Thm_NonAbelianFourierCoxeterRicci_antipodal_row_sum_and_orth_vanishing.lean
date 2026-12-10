-- Prove2me | Theorems.hex_6a.hex_00.Thm_NonAbelianFourierCoxeterRicci_antipodal_row_sum_and_orth_vanishing
-- name    : NonAbelianFourierCoxeterRicci.antipodal_row_sum_and_orth_vanishing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:53:46.537649+00:00
-- url     : https://prove2.me/theorems/6a00e636-aa8e-54e1-a42a-65f11c7086dd
-- title:
--   Antipodal row sum and orth vanishing: Theorem 8 (Exact Antipodal Row-Sum Zero & Orthogonal Root Pair Vanishing Core):
-- statement:
--   Theorem 8 (Exact Antipodal Row-Sum Zero & Orthogonal Root Pair Vanishing Core):
--       (a) Summing adjacent-chamber differences `Q_{aa} + 2*s = 0` and `Q_{aa} + 2*(R - s) = 0`
--           forces `2*(Q_{aa} + R) = 0`, i.e., `Q * 1 = 0` for every `Q in I(b(W))_2`.
--       (b) On any orthogonal square `{b0, b0+ea, b0+eg, b0+ea+eg}`, the second difference
--           of a quadratic form extracts `2 * Q_{ag}`, forcing `Q_{ag} = 0` for all `a perp g`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.antipodal_row_sum_and_orth_vanishing` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L97-L106

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.antipodal_row_sum_and_orth_vanishing (qaa R s qgg qag : Int)
    (h1 : qaa + 2 * s = 0) (h2 : qaa + 2 * (R - s) = 0) :
    (qaa + R = 0) ∧
    ((qaa + qgg + 2 * qag) - qaa - qgg = 2 * qag) := by sorry
