-- Prove2me | Theorems.hex_d9.hex_a6.Thm_NonlocalBochnerDaviesD4MinimalHealing_d3_qutrit_gauge_orthogonality
-- name    : NonlocalBochnerDaviesD4MinimalHealing.d3_qutrit_gauge_orthogonality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:02:58.228349+00:00
-- url     : https://prove2.me/theorems/d9a62d5f-5d95-5871-aa96-52f635eb7a7f
-- title:
--   D3 qutrit gauge orthogonality (ARR-2026-598NVGA40Z8Z980X)
-- statement:
--   Formalized theorem `NonlocalBochnerDaviesD4MinimalHealing.d3_qutrit_gauge_orthogonality` from **The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension d_min = 3 for Irreducibly Coherent Positive Healing** (`ARR-2026-598NVGA40Z8Z980X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L592-L622

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.d3_qutrit_gauge_orthogonality (eps sg sh : Int) :
    let H2 := qutrit2H eps
    let L1 := qutritL1 eps
    let L2 := qutritL2 sg
    let L3 := qutritL3 sg
    let L4 := qutritL4 sg
    let L5 := qutritL5 sh
    let orthRe (L : Mat3) := Mat3.trace (Mat3.mul H2 (Mat3.add (Mat3.dag L) L)) = ZI.zero
    let orthIm (L : Mat3) := Mat3.trace (Mat3.mul H2 (Mat3.mulI (Mat3.sub (Mat3.dag L) L))) = ZI.zero
    orthRe L1 ∧ orthIm L1 ∧
    orthRe L2 ∧ orthIm L2 ∧
    orthRe L3 ∧ orthIm L3 ∧
    orthRe L4 ∧ orthIm L4 ∧
    orthRe L5 ∧ orthIm L5 ∧
    -- And H2 is strictly nonzero whenever eps != 0 (Tr(H2 * H2) = 2*eps^2 > 0):
    (Mat3.trace (Mat3.mul H2 H2) = ⟨2 * eps * eps, 0⟩) ∧
    (eps ≠ 0 → 2 * eps * eps > 0) := by sorry
