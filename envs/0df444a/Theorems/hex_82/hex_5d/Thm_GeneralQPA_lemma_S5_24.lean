-- Prove2me | Theorems.hex_82.hex_5d.Thm_GeneralQPA_lemma_S5_24
-- name    : GeneralQPA.lemma_S5_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:52.311086+00:00
-- url     : https://prove2.me/theorems/825d8577-1482-5000-b37f-e36e616e8f35
-- title:
--   Lemma S5.24 — induced constraints are sandwiched by those of the lowest and highest weight
-- statement:
--   Let $[\nu]_g\subseteq[\lambda]_g$ and $[\mu]_g=[\lambda]_g\setminus[\nu]_g$. For every gWT $\{w\}_g\vdash_d[\lambda]_g$, the constraints induced on $[\nu]_g$ by the restrictions to $[\mu]_g$ (Definition S5.15) satisfy, entrywise,
--
--   $$x\big(\{lw|_{[\mu]_g}\}_g\big)\le x\big(\{w|_{[\mu]_g}\}_g\big)\le x\big(\{hw|_{[\mu]_g}\}_g\big).$$
--
--   Differences from the source:
--   - encoding: symbols 1, …, d and constraint bounds in {1, …, d} → symbols Fin d (0-based) and ℤ-valued bounds restricted to {0, …, d − 1}; reason: a relabelling
--   - encoding: the lowest and highest weight gWTs → any lw, hw with the defining extremality (they are unique when they exist); reason: Definition S5.20
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S5.24, p. 54 (PDF 70)

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.24, PDF 70. For `[ν]_g ⊆ [λ]_g`, `[µ]_g = [λ]_g ∖ [ν]_g` and every gWT `{w}_g` of
`[λ]_g`, the induced constraints satisfy, entrywise,
`x({lw|_{[µ]_g}}) ≤ x({w|_{[µ]_g}}) ≤ x({hw|_{[µ]_g}})` (Eq. (S383)). -/
theorem lemma_S5_24 {d : ℕ} (Λ ν : Finset Box) (hν : ν ⊆ Λ) (lw hw : Λ → Fin d)
    (hlw : IsLowestGWT Λ lw) (hhw : IsHighestGWT Λ hw) (w : Λ → Fin d) (hw' : IsGWT Λ w) :
    ConstraintLE (inducedConstraint ν (restrictG Finset.sdiff_subset lw : (Λ \ ν : Finset Box) → Fin d))
        (inducedConstraint ν (restrictG Finset.sdiff_subset w : (Λ \ ν : Finset Box) → Fin d)) ∧
      ConstraintLE (inducedConstraint ν (restrictG Finset.sdiff_subset w : (Λ \ ν : Finset Box) → Fin d))
        (inducedConstraint ν (restrictG Finset.sdiff_subset hw : (Λ \ ν : Finset Box) → Fin d)) := by sorry

end GeneralQPA
