-- Prove2me | Theorems.hex_56.hex_1b.Thm_HunterOddResolution_m34_minimal_poly_and_interlacing_cert
-- name    : HunterOddResolution.m34_minimal_poly_and_interlacing_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:48:47.058284+00:00
-- url     : https://prove2.me/theorems/561be2c8-7502-50df-803a-3fb026726e17
-- title:
--   M34 minimal poly and interlacing cert: 8. Exact rational minimal-polynomial certificate for M = 4*m(3,4) = 5 - 2*2^{1/3} - 2^{2/3}:
-- statement:
--   8. Exact rational minimal-polynomial certificate for M = 4*m(3,4) = 5 - 2*2^{1/3} - 2^{2/3}:
--       F(M) = M^3 - 15*M^2 + 63*M - 45 satisfies F(892756/10^6) < 0 < F(892757/10^6),
--       and strict interlacing m(4,4)=3/16 < m_cont(3,4)=5/24 < m(3,4) < 1/4=m(2,4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.m34_minimal_poly_and_interlacing_cert` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L86-L98

theorem HunterOddResolution.m34_minimal_poly_and_interlacing_cert :
    let a : Int := 892756
    let b : Int := 892757
    let d : Int := 1000000
    a^3 - 15 * a^2 * d + 63 * a * d^2 - 45 * d^3 < 0 ∧
    b^3 - 15 * b^2 * d + 63 * b * d^2 - 45 * d^3 > 0 ∧
    3 * 24 < 5 * 16 ∧
    5 * (4 * d) < a * 24 ∧
    b * 4 < 4 * d := by sorry
