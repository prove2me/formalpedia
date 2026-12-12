-- Prove2me | Theorems.hex_a8.hex_41.Thm_NonlocalBochnerDaviesD4MinimalHealing_bipartite_kmn_thermal_exact_eigenvalues
-- name    : NonlocalBochnerDaviesD4MinimalHealing.bipartite_kmn_thermal_exact_eigenvalues
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:01:05.489167+00:00
-- url     : https://prove2.me/theorems/a8416c56-3d87-5d2d-938b-3ceafae9812c
-- title:
--   Bipartite kmn thermal exact eigenvalues
-- statement:
--   ============================================================================ Theorem 6: Exact All-(m, n, a, b) Thermal Complete Bipartite K_{m,n} Eigenvalues On Part B (degree m, rate b -> A, neighbors in A have degree n, rate a -> B): eig(1^perp)_B = (3*a*n - b*m)/2 eig(1)_B      = (b*m - a*n)/2 + 2*a*n/(m^2 + n^2) = ((m^2 + n^2)*(b*m - a*n) + 4*a*n) / (2*(m^2 + n^2)) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlocalBochnerDaviesD4MinimalHealing.bipartite_kmn_thermal_exact_eigenvalues` from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L171-L180

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.bipartite_kmn_thermal_exact_eigenvalues (m n a b : Int) :
    -- Cleared Part B eigenvalue on 1 (multiplied by 2*(m^2 + n^2)):
    (m * m + n * n) * (3 * a * n - b * m)
      + (m * m + n * n) * (2 * b * m - 4 * (n - 1) * a)
      - 4 * a * (m * m + n * n - n)
      = (m * m + n * n) * (b * m - a * n) + 4 * a * n ∧
    -- Symmetric specialization a = b (cleared by 2*(m^2+n^2)):
    (m * m + n * n) * (a * m - a * n) + 4 * a * n
      = a * (m * m * m - m * m * n + m * n * n - n * n * n + 4 * n) := by sorry
