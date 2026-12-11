-- Prove2me | Theorems.hex_64.hex_02.Thm_SchurWeylQmc_qutrit_bipartite_collapse_dichotomy
-- name    : SchurWeylQmc.qutrit_bipartite_collapse_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:05:33.481515+00:00
-- url     : https://prove2.me/theorems/64022f52-8e41-5698-8671-e523734ec64e
-- title:
--   Qutrit bipartite collapse dichotomy: Qutrit Bipartite Collapse Dichotomy: for `a >= b >= 1`,
-- statement:
--   Qutrit Bipartite Collapse Dichotomy: for `a >= b >= 1`,
--       `min(a, 2*b) = b` if and only if `a = b`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qutrit_bipartite_collapse_dichotomy` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L349-L353

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qutrit_bipartite_collapse_dichotomy (a b : Int) (_hab : a ≥ b) (hb : b ≥ 1) :
    min a (2 * b) = b ↔ a = b := by sorry
