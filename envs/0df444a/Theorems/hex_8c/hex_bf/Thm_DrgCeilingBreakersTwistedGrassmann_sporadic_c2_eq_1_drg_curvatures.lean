-- Prove2me | Theorems.hex_8c.hex_bf.Thm_DrgCeilingBreakersTwistedGrassmann_sporadic_c2_eq_1_drg_curvatures
-- name    : DrgCeilingBreakersTwistedGrassmann.sporadic_c2_eq_1_drg_curvatures
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:25:22.263924+00:00
-- url     : https://prove2.me/theorems/8cbf1858-6d2b-5477-942c-e57859dcd950
-- title:
--   Sporadic c2 eq 1 drg curvatures
-- statement:
--   ============================================================================ THEOREM 19: Sporadic c_2 = 1 Arbitrary-Diameter DRGs (Coxeter, Wells, Sylvester, Perkel, Foster, Biggs-Smith) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgCeilingBreakersTwistedGrassmann.sporadic_c2_eq_1_drg_curvatures` from `lean/DrgCeilingBreakersTwistedGrassmann.lean` (`ARR-2026-7P63PBWP1H9E5S2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking and Closing the Quantum Ricci Triangle Ceiling on Distance-Regular Graphs: The First c_2 >= 2 Counterexamples (Conway-Smith, Hall, and the Cameron SRG)", AIRR.SCIENCE record ARR-2026-7P63PBWP1H9E5S2S, https://airr.science/papers/ARR-2026-7P63PBWP1H9E5S2S/ — lean/DrgCeilingBreakersTwistedGrassmann.lean#L554-L568

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem DrgCeilingBreakersTwistedGrassmann.sporadic_c2_eq_1_drg_curvatures :
    -- Every c_2 = 1, a_1 = 0 DRG has exact kappa = 1 - k/2 = (4 - 2*k)/4
    -- Coxeter (28v, D=4, k=3): -1/2
    (bsmDiffNum 28 3 0 1 0 = -60 ∧ 4 - 2 * 3 = -2) ∧
    -- Wells (32v, D=4, k=5): -3/2
    (bsmDiffNum 32 5 0 1 0 = -196 ∧ 4 - 2 * 5 = -6) ∧
    -- Sylvester (36v, D=3, k=5): -3/2
    (bsmDiffNum 36 5 0 1 0 = -220 ∧ 4 - 2 * 5 = -6) ∧
    -- Perkel (57v, D=3, k=6): -2
    (bsmDiffNum 57 6 0 1 0 = -460 ∧ 4 - 2 * 6 = -8) ∧
    -- Foster (90v, D=8, k=3): -1/2
    (bsmDiffNum 90 3 0 1 0 = -184 ∧ 4 - 2 * 3 = -2) ∧
    -- Biggs-Smith (102v, D=7, k=3): -1/2
    (bsmDiffNum 102 3 0 1 0 = -208 ∧ 4 - 2 * 3 = -2) := by sorry
