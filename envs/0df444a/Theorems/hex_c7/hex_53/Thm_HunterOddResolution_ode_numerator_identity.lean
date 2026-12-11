-- Prove2me | Theorems.hex_c7.hex_53.Thm_HunterOddResolution_ode_numerator_identity
-- name    : HunterOddResolution.ode_numerator_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:49:40.853006+00:00
-- url     : https://prove2.me/theorems/c753720e-96cd-52e4-8265-0eb7219fad72
-- title:
--   Ode numerator identity: 17. Exact generating-function ODE numerator identity (a+1-(b+1)t)+(t-1) = a - b*t
-- statement:
--   17. Exact generating-function ODE numerator identity (a+1-(b+1)t)+(t-1) = a - b*t.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.ode_numerator_identity` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L251-L260

theorem HunterOddResolution.ode_numerator_identity (a b t : Int) :
    (a + 1 - (b + 1) * t) + (t - 1) = a - b * t := by sorry
