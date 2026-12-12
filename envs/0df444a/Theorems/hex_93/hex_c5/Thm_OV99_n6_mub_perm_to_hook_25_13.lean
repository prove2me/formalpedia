-- Prove2me | Theorems.hex_93.hex_c5.Thm_OV99_n6_mub_perm_to_hook_25_13
-- name    : OV99.n6_mub_perm_to_hook_25_13
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:52:35.32987+00:00
-- url     : https://prove2.me/theorems/93c5c1f4-00fd-525c-a09d-9c7218471565
-- title:
--   N6 mub perm to hook 25 13: Theorem 29: Equivalent n=6 3-basis permanent-to-top-hook bound per >= (25/13) bar_Phi_5
-- statement:
--   Theorem 29: Equivalent n=6 3-basis permanent-to-top-hook bound per >= (25/13) bar_Phi_5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV99.n6_mub_perm_to_hook_25_13` from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L2610-L2613

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.n6_mub_perm_to_hook_25_13 (P S : Int) :
    5 * S ≤ 18 * P ↔ 5 * (S - P) ≤ 13 * P := by sorry
