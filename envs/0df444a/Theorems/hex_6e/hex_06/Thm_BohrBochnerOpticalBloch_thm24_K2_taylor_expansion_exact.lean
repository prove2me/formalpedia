-- Prove2me | Theorems.hex_6e.hex_06.Thm_BohrBochnerOpticalBloch_thm24_K2_taylor_expansion_exact
-- name    : BohrBochnerOpticalBloch.thm24_K2_taylor_expansion_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:35:39.430591+00:00
-- url     : https://prove2.me/theorems/6e06f99b-fb20-5a9d-957a-c9dd28c4a440
-- title:
--   Thm24 K2 taylor expansion exact: Theorem 24: GENUINE cleared-denominator polynomial Taylor expansion of P_{K_2}(1+d, h; k):
-- statement:
--   Theorem 24: GENUINE cleared-denominator polynomial Taylor expansion of P_{K_2}(1+d, h; k):
--       Substituting g = 1 + d and k = (27 + 9*d - (32*h^2 + 3)*d^2) / 36 into
--       36^3 * P_{K_2}(g, h; k) = 16*g*K^3 - 144*(6*g^2+8*g+1)*K^2 + 5184*(2*g^3+9*g^2+6*g+1)*K
--                                 - 46656*(2*g+1)^3 + 46656*4*h^2*(g-1)^2*(2*g+3) - 5184*4*h^2*(g-1)^2*4*K
--       equals d^3 * Q(d, h) identically (all d^0, d^1, d^2 terms vanish identically)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm24_K2_taylor_expansion_exact` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L309-L340

theorem BohrBochnerOpticalBloch.thm24_K2_taylor_expansion_exact (h d : Int) :
    let g := 1 + d
    let K := 27 + 9 * d - (32 * h * h + 3) * d * d
    let lhs := 16 * g * K * K * K
               - 144 * (6 * g * g + 8 * g + 1) * K * K
               + 5184 * (2 * g * g * g + 9 * g * g + 6 * g + 1) * K
               - 46656 * (2 * g + 1) * (2 * g + 1) * (2 * g + 1)
               + 186624 * h * h * d * d * (2 * g + 3)
               - 20736 * h * h * d * d * K
    let Q := -524288 * d * d * d * d * h * h * h * h * h * h
             - 147456 * d * d * d * d * h * h * h * h
             - 13824 * d * d * d * d * h * h
             - 432 * d * d * d * d
             - 524288 * d * d * d * h * h * h * h * h * h
             - 589824 * d * d * d * h * h * h * h
             - 96768 * d * d * d * h * h
             - 4320 * d * d * d
             - 1179648 * d * d * h * h * h * h
             - 179712 * d * d * h * h
             - 6480 * d * d
             - 221184 * d * h * h * h * h
             - 311040 * d * h * h
             + 7776 * d
             - 435456 * h * h
             + 11664
    lhs = d * d * d * Q := by sorry
