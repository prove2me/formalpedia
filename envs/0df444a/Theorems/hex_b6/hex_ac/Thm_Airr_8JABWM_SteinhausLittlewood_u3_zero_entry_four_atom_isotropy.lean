-- Prove2me | Theorems.hex_b6.hex_ac.Thm_Airr_8JABWM_SteinhausLittlewood_u3_zero_entry_four_atom_isotropy
-- name    : Airr_8JABWM.SteinhausLittlewood.u3_zero_entry_four_atom_isotropy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:10:41.859059+00:00
-- url     : https://prove2.me/theorems/b6ace815-590c-5d71-8fdf-765e93319b93
-- title:
--   U3 zero entry four atom isotropy: For any 3x3 unitary with U_{13} = 0 (up to diagonal phases, row 1 = (c, s, 0),
-- statement:
--   For any 3x3 unitary with U_{13} = 0 (up to diagonal phases, row 1 = (c, s, 0),
--       row 2 = (-s*a, c*a, b)), the 4 vectors
--         v1 = (1,  i,  w1), v2 = (1,  i, -w1),
--         v3 = (1, -i,  w2), v4 = (1, -i, -w2)
--       have uniform sum sum_{k=1}^4 v_k v_k^* = 4 I_3 for ANY unimodular w1, w2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.u3_zero_entry_four_atom_isotropy` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L280-L314

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.u3_zero_entry_four_atom_isotropy (w1 w2 : GInt)
    (hw1 : w1.normSq = 1) (hw2 : w2.normSq = 1) :
    let i := GInt.imUnit
    let ni := GInt.neg GInt.imUnit
    -- (1,2) entry: (-i) + (-i) + i + i = 0
    (ni + ni + i + i = GInt.zero) ∧
    -- (1,3) entry: w1^* + (-w1)^* + w2^* + (-w2)^* = 0
    (w1.conj + (GInt.neg w1).conj + w2.conj + (GInt.neg w2).conj = GInt.zero) ∧
    -- (2,3) entry: i*w1^* + i*(-w1)^* + (-i)*w2^* + (-i)*(-w2)^* = 0
    (i * w1.conj + i * (GInt.neg w1).conj + ni * w2.conj + ni * (GInt.neg w2).conj = GInt.zero) ∧
    -- (3,3) entry: |w1|^2 + |-w1|^2 + |w2|^2 + |-w2|^2 = 4
    (w1.normSq + (GInt.neg w1).normSq + w2.normSq + (GInt.neg w2).normSq = 4) := by sorry
