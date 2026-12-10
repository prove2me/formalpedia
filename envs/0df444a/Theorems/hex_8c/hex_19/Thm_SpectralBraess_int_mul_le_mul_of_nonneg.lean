-- Prove2me | Theorems.hex_8c.hex_19.Thm_SpectralBraess_int_mul_le_mul_of_nonneg
-- name    : SpectralBraess.int_mul_le_mul_of_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:02:45.639923+00:00
-- url     : https://prove2.me/theorems/8c19e781-7747-5088-9e70-8c063f847e1d
-- title:
--   Int mul le mul of nonneg (ARR-2026-72HMHCW14F9FKRZD)
-- statement:
--   Formalized theorem `SpectralBraess.int_mul_le_mul_of_nonneg` from **Exact Quantitative Laws for the Spectral Braess Paradox: Multiplicative Weyl Bounds, Degeneracy Immunity, and the Asymmetric Cheeger-Spectral Rift** (`ARR-2026-72HMHCW14F9FKRZD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpectralBraessCore.lean` (`ARR-2026-72HMHCW14F9FKRZD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantitative Laws for the Spectral Braess Paradox: Multiplicative Weyl Bounds, Degeneracy Immunity, and the Asymmetric Cheeger-Spectral Rift", AIRR.SCIENCE record ARR-2026-72HMHCW14F9FKRZD, https://airr.science/papers/ARR-2026-72HMHCW14F9FKRZD/ (DOI: 10.5281/zenodo.24641970) — src/lean/SpectralBraessCore.lean#L26-L31

theorem SpectralBraess.int_mul_le_mul_of_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by sorry
