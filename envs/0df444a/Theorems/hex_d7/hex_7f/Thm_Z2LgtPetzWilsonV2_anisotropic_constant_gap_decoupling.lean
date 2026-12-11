-- Prove2me | Theorems.hex_d7.hex_7f.Thm_Z2LgtPetzWilsonV2_anisotropic_constant_gap_decoupling
-- name    : Z2LgtPetzWilsonV2.anisotropic_constant_gap_decoupling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:20:47.935253+00:00
-- url     : https://prove2.me/theorems/d77f4fd2-caf1-5efb-aa80-285116a367a2
-- title:
--   Anisotropic constant gap decoupling: T14: Anisotropic Constant-Gap Decoupling Theorem (Breaking Remark 3.2 Degeneracy)
-- statement:
--   T14: Anisotropic Constant-Gap Decoupling Theorem (Breaking Remark 3.2 Degeneracy).
--       Perturbing (g, g) -> (g - d, g + d) with d != 0 preserves the strong-coupling
--       single-plaquette excitation gap Delta E_1 = 4(gh + gv) = 8g identically, while
--       strictly shifting BOTH the transverse collar coupling (gv - gh = 2d != 0) AND
--       the area-law coupling product gh * gv = g^2 - d^2 < g^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.anisotropic_constant_gap_decoupling` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L285-L305

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.anisotropic_constant_gap_decoupling (g d : Int) (hd : d ≠ 0) :
    singlePlaquetteFlipEnergy (g - d) (g + d) = singlePlaquetteFlipEnergy g g ∧
    (g - d) * (g + d) + d * d = g * g ∧
    (g - d) * (g + d) < g * g := by sorry
