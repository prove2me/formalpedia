-- Prove2me | Theorems.hex_a1.hex_3c.Thm_Z2LgtPetzWilsonV2_rectangle_wilson_perimeter_energy
-- name    : Z2LgtPetzWilsonV2.rectangle_wilson_perimeter_energy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:19:49.623716+00:00
-- url     : https://prove2.me/theorems/a13c7872-278a-508d-9ac8-e68f284e77cd
-- title:
--   Rectangle wilson perimeter energy: T7: Exact anisotropic electric energy Delta E(R, T) = 4 R gh + 4 T gv of a
-- statement:
--   T7: Exact anisotropic electric energy Delta E(R, T) = 4 R gh + 4 T gv of a
--       rectangular R x T Wilson loop excitation from the zero-flux vacuum.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.rectangle_wilson_perimeter_energy` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L101-L127

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.rectangle_wilson_perimeter_energy (R T : Int) (gh gv : Int) :
    (2 * R) * (2 * gh) + (2 * T) * (2 * gv) = 4 * R * gh + 4 * T * gv := by sorry
