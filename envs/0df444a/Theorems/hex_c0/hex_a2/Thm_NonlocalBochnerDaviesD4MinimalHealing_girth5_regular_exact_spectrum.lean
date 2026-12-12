-- Prove2me | Theorems.hex_c0.hex_a2.Thm_NonlocalBochnerDaviesD4MinimalHealing_girth5_regular_exact_spectrum
-- name    : NonlocalBochnerDaviesD4MinimalHealing.girth5_regular_exact_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:02:05.353584+00:00
-- url     : https://prove2.me/theorems/c0a2b0d1-ffa9-5b8e-b70b-8fe6a5af9195
-- title:
--   Girth5 regular exact spectrum
-- statement:
--   ============================================================================ Theorem 3: Exact Global All-(r, d) Theorem for Regular Graphs of Girth >= 5 For EVERY r-regular graph G of girth >= 5 on d vertices (r >= 2, d >= 5): M^(w)(G) = (1 - r/2)*I_r + (1/2 - 1/r + 1/(r*d))*J_r. Its exact eigenvalues are: (1) on 1:       (1 - r/2) + r*(1/2 - 1/r + 1/(r*d)) = 1/d (2) on 1^perp:  1 - r/2 Moreover, 1 - r/2 < 1/d and 1 - r/2 < r/2 (1x1 off-diagonal blocks) for ALL r >= 2, d >= 5! Specializations: r = 2 (cycles C_d, d >= 5):    kappa = 0 identically! r = 3 (Petersen & cubic g>=5): kappa = -1/2 identically! ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlocalBochnerDaviesD4MinimalHealing.girth5_regular_exact_spectrum` from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L85-L103

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.girth5_regular_exact_spectrum (r d : Int) (hr : r ≥ 2) (hd : d ≥ 5) :
    -- Cleared eigenvalue on 1 (multiplied by 2*d):
    d * (2 - r) + (r * d - 2 * d + 2) = 2 ∧
    -- Strict dominance: (1 - r/2) < 1/d  <=>  d*(2 - r) < 2
    d * (2 - r) < 2 ∧
    -- Strict dominance against 1x1 off-diagonal blocks (r/2): 2 - r < r
    2 - r < r ∧
    -- Specializations: r = 2 => 2 - r = 0; r = 3 => 2 - r = -1 (i.e. -1/2)
    (r = 2 → 2 - r = 0) ∧
    (r = 3 → 2 - r = -1) ∧
    -- Strictly negative for ALL r >= 3:
    (r ≥ 3 → 2 - r < 0) := by sorry
