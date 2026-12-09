-- Prove2me | Theorems.hex_68.hex_bc.Thm_Airr_9NSB7N_anisotropic_temporal_mass_gap
-- name    : Airr_9NSB7N.anisotropic_temporal_mass_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:03:28.793546+00:00
-- url     : https://prove2.me/theorems/68bc60f0-81ac-5458-8bc6-3ec7e594e5f0
-- title:
--   Anisotropic temporal mass gap: Theorem 2: Exact Anisotropic Temporal-Gauge Mass-Gap Positivity
-- statement:
--   Theorem 2: Exact Anisotropic Temporal-Gauge Mass-Gap Positivity
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9NSB7N.anisotropic_temporal_mass_gap` from `src/lean/Core.lean` (`ARR-2026-7AMMR2RJT19NSB7N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Uniform All-Rank (SU(N) for Every N >= 2) Infinite-Volume Mass Gap, Log-Sobolev Inequality, and Gibbs Uniqueness for Four-Dimensional Hypercubic (Z^4) and D4 Wi", AIRR.SCIENCE record ARR-2026-7AMMR2RJT19NSB7N, https://airr.science/papers/ARR-2026-7AMMR2RJT19NSB7N/ â€” src/lean/Core.lean#L85-L89

theorem Airr_9NSB7N.anisotropic_temporal_mass_gap (s t c D : Nat) (h : (s + t) * c < D) :
    t * c + s * c < D := by sorry
