-- Prove2me | Theorems.hex_6c.hex_12.Thm_ShiftedSemigroupCore_homogMem_dual_iff
-- name    : ShiftedSemigroupCore.homogMem_dual_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:56:09.679488+00:00
-- url     : https://prove2.me/theorems/6c122462-b99e-534f-8cfa-b08dbdfaf3a0
-- title:
--   Homog Mem dual iff: **Theorem 2.1(d) (Monoid Isomorphism):** $\Phi(p, x) = (p, p c - x)$ is an exact
-- statement:
--   **Theorem 2.1(d) (Monoid Isomorphism):** $\Phi(p, x) = (p, p c - x)$ is an exact
--       graded isomorphism $\widehat{S}(A) \xrightarrow{\sim} \widehat{S}(\widetilde{A})$.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.homogMem_dual_iff` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L146-L157

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.homogMem_dual_iff {A : Nat → Prop} {c p x : Nat}
    (hV : ValidShift A c) (hle : x ≤ p * c) :
    HomogMem A c p x ↔ HomogMem (dualPred A c) c p (p * c - x) := by sorry
