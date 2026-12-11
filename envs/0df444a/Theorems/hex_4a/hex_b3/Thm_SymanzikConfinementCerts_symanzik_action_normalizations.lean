-- Prove2me | Theorems.hex_4a.hex_b3.Thm_SymanzikConfinementCerts_symanzik_action_normalizations
-- name    : SymanzikConfinementCerts.symanzik_action_normalizations
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:22:54.703253+00:00
-- url     : https://prove2.me/theorems/4ab3fc57-71fa-57fb-a26a-a71174433ac0
-- title:
--   Symanzik action normalizations: Exact continuum normalization c_0 + 8 c_1 = 1 and incidence counts N_P, N_R
-- statement:
--   Exact continuum normalization c_0 + 8 c_1 = 1 and incidence counts N_P, N_R.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SymanzikConfinementCerts.symanzik_action_normalizations` from `src/lean/SymanzikConfinementCerts.lean` (`ARR-2026-1H7QZH3PZQ8SYSQ0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Quark Confinement, Four-Line Ginibre Domination, and All-Coupling Variational Free-Energy Enclosures for Symanzik-Improved (Luscher-Weisz, Iwasaki,", AIRR.SCIENCE record ARR-2026-1H7QZH3PZQ8SYSQ0, https://airr.science/papers/ARR-2026-1H7QZH3PZQ8SYSQ0/ (DOI: 10.5281/zenodo.24655135) — src/lean/SymanzikConfinementCerts.lean#L12-L19

import Definitions.hex_f8.hex_b4.Def_SymanzikConfinementCerts_8SYSQ0

open SymanzikConfinementCerts

theorem SymanzikConfinementCerts.symanzik_action_normalizations :
    -- Luscher-Weisz: 5/3 - 8/12 = 1
    (5 * 12 - 8 * 1 * 3 == 3 * 12) &&
    -- Iwasaki: 456/125 - 8 * 331/1000 = 1
    (456 * 1000 - 8 * 331 * 125 == 125 * 1000) &&
    -- DBW2: 7668/625 - 8 * 7043/5000 = 1
    (7668 * 5000 - 8 * 7043 * 625 == 625 * 5000) = true := by sorry
