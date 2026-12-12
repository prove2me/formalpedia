-- Prove2me | Theorems.hex_6e.hex_23.Thm_ForgottenOrderV2_tetrahedral_bloch_gap_exact
-- name    : ForgottenOrderV2.tetrahedral_bloch_gap_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:29:46.61873+00:00
-- url     : https://prove2.me/theorems/6e232831-1d29-59af-b419-eebdfa78b00e
-- title:
--   Tetrahedral bloch gap exact: Tetrahedral Bloch dissipation matrix `G = (2/3) [Tr(cof M) I_3 - cof M]`:
-- statement:
--   Tetrahedral Bloch dissipation matrix `G = (2/3) [Tr(cof M) I_3 - cof M]`:
--   For `M = 4 I_3`, `cof M = 16 I_3`, `Tr(cof M) = 48`, so `3 * G = 2 * (48 - 16) I_3 = 64 I_3`,
--   giving gap `64 / 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.tetrahedral_bloch_gap_exact` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L338-L348

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.tetrahedral_bloch_gap_exact :
    let M : Fin 3 → Fin 3 → Int := fun r c => if r = c then 4 else 0
    let trCof := cofEntry M 0 0 + cofEntry M 1 1 + cofEntry M 2 2
    ∀ r c : Fin 3,
      2 * ((if r = c then trCof else 0) - cofEntry M r c) = (if r = c then 64 else 0) := by sorry
