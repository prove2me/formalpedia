-- Prove2me | Theorems.hex_6b.hex_a1.Thm_CliffordSchurWeyl_thm16_unbalanced_p1_floor
-- name    : CliffordSchurWeyl.thm16_unbalanced_p1_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:28:13.773778+00:00
-- url     : https://prove2.me/theorems/6ba1ff9b-94c2-5282-89d3-9efeecbd8b1c
-- title:
--   Thm16 unbalanced p1 floor: Theorem 16: Unbalanced |P|=1, |M|=5 floor: 4 p^2 - (12/5) pq + (4/5) q^2 >= 11/25 q^2 > 3/8 q^2
-- statement:
--   Theorem 16: Unbalanced |P|=1, |M|=5 floor: 4 p^2 - (12/5) pq + (4/5) q^2 >= 11/25 q^2 > 3/8 q^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm16_unbalanced_p1_floor` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L491-L500

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm16_unbalanced_p1_floor (p q : Int) :
    11 * (q * q) ≤ 25 * (4 * (p * p)) - 60 * (p * q) + 20 * (q * q) ∧ 11 * 8 > 3 * 25 := by sorry
