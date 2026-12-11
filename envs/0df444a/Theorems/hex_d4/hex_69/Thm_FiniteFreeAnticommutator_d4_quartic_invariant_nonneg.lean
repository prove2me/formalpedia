-- Prove2me | Theorems.hex_d4.hex_69.Thm_FiniteFreeAnticommutator_d4_quartic_invariant_nonneg
-- name    : FiniteFreeAnticommutator.d4_quartic_invariant_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:37:24.727459+00:00
-- url     : https://prove2.me/theorems/d46973c1-7396-5068-ad08-ddd17d3f25fa
-- title:
--   D4 quartic invariant nonneg: Corollary: `s2^2 - 3 s1 s3 + 12 s4 ≥ 0` for all real/integer quartic spectra
-- statement:
--   Corollary: `s2^2 - 3 s1 s3 + 12 s4 ≥ 0` for all real/integer quartic spectra.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d4_quartic_invariant_nonneg` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L339-L352

theorem FiniteFreeAnticommutator.d4_quartic_invariant_nonneg (a1 a2 a3 a4 : Int) :
    let s1 := a1 + a2 + a3 + a4
    let s2 := a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4
    let s3 := a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4
    let s4 := a1 * a2 * a3 * a4
    0 ≤ s2 * s2 - 3 * s1 * s3 + 12 * s4 := by sorry
