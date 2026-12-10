-- Prove2me | Theorems.hex_a8.hex_32.Thm_BrauerEPRMatching_star_monogamy_inversion_unsaturated
-- name    : BrauerEPRMatching.star_monogamy_inversion_unsaturated
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:53:18.052923+00:00
-- url     : https://prove2.me/theorems/a832177c-1972-5745-a9cf-5e3b37409036
-- title:
--   Star monogamy inversion unsaturated: T33: For all d >= 3 and k >= 2 (unsaturated regime k <= d - 1): SO(d) EPR < SU(d) Swap
-- statement:
--   T33: For all d >= 3 and k >= 2 (unsaturated regime k <= d - 1): SO(d) EPR < SU(d) Swap.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.star_monogamy_inversion_unsaturated` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L327-L333

theorem BrauerEPRMatching.star_monogamy_inversion_unsaturated (d k : Int) (hd : 3 ≤ d) (hk : 2 ≤ k) :
    k + d - 1 < d * k := by sorry
