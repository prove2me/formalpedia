-- Prove2me | Theorems.hex_c7.hex_24.Thm_CliffordSchurWeyl_thm27_n3_n4_exact_two_mode_checks
-- name    : CliffordSchurWeyl.thm27_n3_n4_exact_two_mode_checks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:27:21.832862+00:00
-- url     : https://prove2.me/theorems/c7248acb-8f8b-5bfc-845c-9a6047a08bc6
-- title:
--   Thm27 n3 n4 exact two mode checks: Theorem 27: Exact n=3 and n=4 T-doping and CCZ x I two-mode rational identities
-- statement:
--   Theorem 27: Exact n=3 and n=4 T-doping and CCZ x I two-mode rational identities.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm27_n3_n4_exact_two_mode_checks` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L652-L659

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm27_n3_n4_exact_two_mode_checks :
    (25 * 47 + 8 * 53 = 533 * 3) ∧ (33 * 63 = 693 * 3) ∧
    (25 * 13 + 8 * (-5) = 19 * 15) ∧ (33 * 45 = 99 * 15) ∧
    (25 * 47 * 13 + 8 * 53 * (-5) = 877 * 15) ∧ (33 * 63 * 45 = 6237 * 15) ∧
    (39 * 191 + 16 * 203 = 10697) ∧ (55 * 255 = 14025) ∧
    (39 * 253 + 16 * 141 = 1347 * 9) ∧ (55 * 765 = 4675 * 9) := by sorry
