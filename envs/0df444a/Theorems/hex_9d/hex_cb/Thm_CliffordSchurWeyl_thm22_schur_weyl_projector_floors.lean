-- Prove2me | Theorems.hex_9d.hex_cb.Thm_CliffordSchurWeyl_thm22_schur_weyl_projector_floors
-- name    : CliffordSchurWeyl.thm22_schur_weyl_projector_floors
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:27:10.124728+00:00
-- url     : https://prove2.me/theorems/9dcb7119-5d96-588c-8b0c-5264d52615ff
-- title:
--   Thm22 schur weyl projector floors: Theorem 22: Exact Schur-Weyl projector floor denominators:
-- statement:
--   Theorem 22: Exact Schur-Weyl projector floor denominators:
--       d(d+3) - 4 = (d-1)(d+4), d(d-3) - 4 = (d+1)(d-4), d^2 - 4 = (d-2)(d+2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm22_schur_weyl_projector_floors` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L559-L568

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm22_schur_weyl_projector_floors (d : Int) :
    (d * (d + 3) - 4 = (d - 1) * (d + 4)) ∧
    (d * (d - 3) - 4 = (d + 1) * (d - 4)) ∧
    (d * d - 4 = (d - 2) * (d + 2)) := by sorry
