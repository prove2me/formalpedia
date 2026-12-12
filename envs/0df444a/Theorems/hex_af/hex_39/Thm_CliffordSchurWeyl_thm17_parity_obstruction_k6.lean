-- Prove2me | Theorems.hex_af.hex_39.Thm_CliffordSchurWeyl_thm17_parity_obstruction_k6
-- name    : CliffordSchurWeyl.thm17_parity_obstruction_k6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:26:35.753272+00:00
-- url     : https://prove2.me/theorems/af39deef-ea2a-580b-8736-8b1683bb97fd
-- title:
--   Thm17 parity obstruction k6: Theorem 17: 6 != 0 (mod 4) sign-parity obstruction: for n1 + n2 + n3 + n4 = 6,
-- statement:
--   Theorem 17: 6 != 0 (mod 4) sign-parity obstruction: for n1 + n2 + n3 + n4 = 6,
--       the three pairwise sign sums s1, s2, s3 satisfy s1 + s2 + s3 = 4 n1 - 6 != 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm17_parity_obstruction_k6` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L502-L509

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm17_parity_obstruction_k6 (n1 n2 n3 n4 : Int) (hsum : n1 + n2 + n3 + n4 = 6) :
    let s1 := (n1 + n2) - (n3 + n4)
    let s2 := (n1 + n3) - (n2 + n4)
    let s3 := (n1 + n4) - (n2 + n3)
    s1 + s2 + s3 = 4 * n1 - 6 ∧ ¬(s1 = 0 ∧ s2 = 0 ∧ s3 = 0) := by sorry
