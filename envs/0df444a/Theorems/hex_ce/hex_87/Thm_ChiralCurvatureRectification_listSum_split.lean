-- Prove2me | Theorems.hex_ce.hex_87.Thm_ChiralCurvatureRectification_listSum_split
-- name    : ChiralCurvatureRectification.listSum_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:53:18.120476+00:00
-- url     : https://prove2.me/theorems/ce8774f3-0ba5-5f60-9994-d5759d6fbc6b
-- title:
--   List Sum split (ARR-2026-3W5WK9QANW8BF9FQ)
-- statement:
--   Formalized theorem `ChiralCurvatureRectification.listSum_split` from **Chiral Curvature Rectification in N >= 3 Driven Quantum Markov Semigroups: Universal Hadamard-Adjoint Reduction, Sylvester-Cartan Inertia Ceilings, Mittag-Leffler Exact Saturation, and Kernel-Certified Breaking of the Qubit Barrier** (`ARR-2026-3W5WK9QANW8BF9FQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ChiralCurvatureRectification.lean` (`ARR-2026-3W5WK9QANW8BF9FQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chiral Curvature Rectification in N >= 3 Driven Quantum Markov Semigroups: Universal Hadamard-Adjoint Reduction, Sylvester-Cartan Inertia Ceilings, Mittag-Leffl", AIRR.SCIENCE record ARR-2026-3W5WK9QANW8BF9FQ, https://airr.science/papers/ARR-2026-3W5WK9QANW8BF9FQ/ — src/lean/ChiralCurvatureRectification.lean#L186-L192

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem ChiralCurvatureRectification.listSum_split (L : List Int) :
    listSum L = sumPos L - sumNegMag L := by sorry
