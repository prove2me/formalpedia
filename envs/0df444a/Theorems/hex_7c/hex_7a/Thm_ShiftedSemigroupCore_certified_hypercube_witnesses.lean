-- Prove2me | Theorems.hex_7c.hex_7a.Thm_ShiftedSemigroupCore_certified_hypercube_witnesses
-- name    : ShiftedSemigroupCore.certified_hypercube_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:52:02.782121+00:00
-- url     : https://prove2.me/theorems/7c7a13b0-056c-520a-ac65-b0333a46519e
-- title:
--   Certified hypercube witnesses: Kernel-certified witnesses across $m \in \{2, 3, 4, 5\}$, including the first
-- statement:
--   Kernel-certified witnesses across $m \in \{2, 3, 4, 5\}$, including the first
--       4-generator ceiling breach $A_{3, 5}$ ($c = 31$, $|\mathrm{Peak}| = 30 > 28 = c - 3$,
--       $t = 61 > 59 = 2c - 3$), the first $2c$ breach $A_{3, 6}$ ($c = 43, t = 91 > 86$),
--       and coupled explosion $A_{5, 5}$ ($c = 781$, $|\mathrm{Peak}| = 1320$, $t = 2101$).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.certified_hypercube_witnesses` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L973-L987

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.certified_hypercube_witnesses :
    geomSpan 4 2 = 5 ∧ hypercubePeakCount 2 4 = 2 ∧ hypercubeTypeR1 2 4 = 7 ∧
    geomSpan 3 3 = 13 ∧ hypercubePeakCount 3 3 = 6 ∧ hypercubeTypeR1 3 3 = 19 ∧
    geomSpan 4 3 = 21 ∧ hypercubePeakCount 3 4 = 16 ∧ hypercubeTypeR1 3 4 = 37 ∧
    geomSpan 5 3 = 31 ∧ hypercubePeakCount 3 5 = 30 ∧ hypercubeTypeR1 3 5 = 61 ∧
    hypercubeTypeR1 3 5 > 2 * geomSpan 5 3 - 3 ∧
    geomSpan 6 3 = 43 ∧ hypercubePeakCount 3 6 = 48 ∧ hypercubeTypeR1 3 6 = 91 ∧
    hypercubeTypeR1 3 6 > 2 * geomSpan 6 3 ∧
    geomSpan 3 4 = 40 ∧ hypercubePeakCount 4 3 = 25 ∧ hypercubeTypeR1 4 3 = 65 ∧
    geomSpan 5 5 = 781 ∧ hypercubePeakCount 5 5 = 1320 ∧ hypercubeTypeR1 5 5 = 2101 := by sorry
