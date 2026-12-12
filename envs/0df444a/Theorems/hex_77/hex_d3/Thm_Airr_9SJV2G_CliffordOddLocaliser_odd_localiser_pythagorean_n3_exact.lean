-- Prove2me | Theorems.hex_77.hex_d3.Thm_Airr_9SJV2G_CliffordOddLocaliser_odd_localiser_pythagorean_n3_exact
-- name    : Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_pythagorean_n3_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:35:15.87953+00:00
-- url     : https://prove2.me/theorems/77d38b74-2f2a-5443-a68f-a233a3fa9350
-- title:
--   Odd localiser pythagorean n3 exact: Exact kernel check of `pyth6M`: symmetric, minimal polynomial `(M-5I)(M-I)(M+4I)=0`,
-- statement:
--   Exact kernel check of `pyth6M`: symmetric, minimal polynomial `(M-5I)(M-I)(M+4I)=0`,
--       and power traces `Tr(M)=0, Tr(M^2)=60, Tr(M^3)=0, Tr(M^4)=1140` uniquely fixing
--       multiplicities `(5:1, 1:3, -4:2)` (`sig = +2`, exact gap `1` corresponding to `mu_0 = 1/2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_pythagorean_n3_exact` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L185-L197

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_pythagorean_n3_exact :
    (∀ r c : Fin 6, pyth6M r c = pyth6M c r) ∧
    (∀ r c : Fin 6,
      mat6MulI (mat6MulI (mat6ShiftI pyth6M (-5)) (mat6ShiftI pyth6M (-1)))
        (mat6ShiftI pyth6M 4) r c = 0) ∧
    mat6TrI pyth6M = 0 ∧
    mat6TrI (mat6MulI pyth6M pyth6M) = 60 ∧
    mat6TrI (mat6MulI (mat6MulI pyth6M pyth6M) pyth6M) = 0 ∧
    mat6TrI (mat6MulI (mat6MulI pyth6M pyth6M) (mat6MulI pyth6M pyth6M)) = 1140 := by sorry
