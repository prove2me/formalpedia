-- Prove2me | Theorems.hex_d7.hex_37.Thm_DrgCeilingBreakersTwistedGrassmann_locally_petersen_dichotomy_hall_1980
-- name    : DrgCeilingBreakersTwistedGrassmann.locally_petersen_dichotomy_hall_1980
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:24:34.759937+00:00
-- url     : https://prove2.me/theorems/d737900b-92c3-57d4-8bd4-e70158ab0a6b
-- title:
--   Locally petersen dichotomy hall 1980
-- statement:
--   ============================================================================ THEOREM 2: Complete Curvature Dichotomy of All Three Locally Petersen Graphs (Hall 1980) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgCeilingBreakersTwistedGrassmann.locally_petersen_dichotomy_hall_1980` from `lean/DrgCeilingBreakersTwistedGrassmann.lean` (`ARR-2026-7P63PBWP1H9E5S2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking and Closing the Quantum Ricci Triangle Ceiling on Distance-Regular Graphs: The First c_2 >= 2 Counterexamples (Conway-Smith, Hall, and the Cameron SRG)", AIRR.SCIENCE record ARR-2026-7P63PBWP1H9E5S2S, https://airr.science/papers/ARR-2026-7P63PBWP1H9E5S2S/ — lean/DrgCeilingBreakersTwistedGrassmann.lean#L52-L64

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem DrgCeilingBreakersTwistedGrassmann.locally_petersen_dichotomy_hall_1980 :
    -- 1. Conway-Smith (63v, D=4, k=10, a1=3, c2=2): x=1 breaks ceiling (3/4 < 193/252, deficit -1/63)
    bsmDiffNum 63 10 3 2 1 = -8 ∧
    bsmDiffNum 63 10 3 2 (-2) = 3016 ∧
    ((4 : Int) * 1 * (1 - 3) + 2 * 10 * (2 - 2) + 2 * (3 + 4)) = 6 ∧
    -- 2. Hall / Doro (65v, D=3, k=10, a1=3, c2=2): x=1 breaks ceiling (3/4 < 199/260, deficit -1/65)
    bsmDiffNum 65 10 3 2 1 = -8 ∧
    bsmDiffNum 65 10 3 2 (-2) = 3112 ∧
    -- 3. Complement of T(7) = KG(7,2) (21v, D=2, k=10, a1=3, c2=6): saturates at 67/84 via M > 0
    parabolaMarginNum 21 10 3 6 = 1971 ∧
    bsmDiffNum 21 10 3 6 1 = 1992 ∧
    bsmDiffNum 21 10 3 6 (-2) = 3000 := by sorry
