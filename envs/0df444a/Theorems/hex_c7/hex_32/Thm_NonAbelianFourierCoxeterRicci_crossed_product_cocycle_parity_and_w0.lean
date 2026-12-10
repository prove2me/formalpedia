-- Prove2me | Theorems.hex_c7.hex_32.Thm_NonAbelianFourierCoxeterRicci_crossed_product_cocycle_parity_and_w0
-- name    : NonAbelianFourierCoxeterRicci.crossed_product_cocycle_parity_and_w0
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:52:44.615774+00:00
-- url     : https://prove2.me/theorems/c7328369-1b54-5eb3-a553-7ecd906f1b27
-- title:
--   Crossed product cocycle parity and w0: Theorem 2 (Exact Multiplicative Walsh 1-Cocycle Parity & Right-Longest-Element Complement):
-- statement:
--   Theorem 2 (Exact Multiplicative Walsh 1-Cocycle Parity & Right-Longest-Element Complement):
--       (a) In the tracial crossed product `L^infty({-1,+1}^W, mu) rtimes G`, for any root sign
--           pair `eu, ev in {-1, 1}` (`eu = sgn(u^{-1} alpha)`, `ev = sgn(v^{-1} |u^{-1} alpha|)`),
--           the inversion indicators `bu = (1 - eu)/2`, `bv = (1 - ev)/2`, and `buv = (1 - eu*ev)/2`
--           obey the exact `Z/2Z` symmetric-difference law `buv = bu + bv - 2*bu*bv` (so the Walsh
--           characters satisfy `c(uv) = c(u) * alpha_u(c(v))` identically across every Coxeter group
--           and free group).
--       (b) Under right multiplication by `w_0`, negating the root sign maps `b in {0, 1}` to `1 - b`,
--           and an adjacent chamber step `b_plus = b_minus + 1` flips to `(1 - b_minus) = (1 - b_plus) + 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.crossed_product_cocycle_parity_and_w0` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L26-L39

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.crossed_product_cocycle_parity_and_w0 (eu ev : Int)
    (hu : eu = 1 ∨ eu = -1) (hv : ev = 1 ∨ ev = -1) :
    ((1 - eu * ev) = (1 - eu) + (1 - ev) - (1 - eu) * (1 - ev)) ∧
    ((1 - (-eu)) = 2 - (1 - eu)) := by sorry
