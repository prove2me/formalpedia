-- Prove2me | Theorems.hex_b6.hex_f2.Thm_TwoTorsionPyramidsAndP5P6Core_thm4_finite_exact_certificates
-- name    : TwoTorsionPyramidsAndP5P6Core.thm4_finite_exact_certificates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:55:04.28615+00:00
-- url     : https://prove2.me/theorems/b6f244d3-5d83-588c-8304-9600fd59717f
-- title:
--   Thm4 finite exact certificates: Theorem 4: Zero-axiom finite arithmetic certificates for concrete F84 instances
-- statement:
--   Theorem 4: Zero-axiom finite arithmetic certificates for concrete F84 instances.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoTorsionPyramidsAndP5P6Core.thm4_finite_exact_certificates` from `src/lean/TwoTorsionPyramidsAndP5P6Core.lean` (`ARR-2026-771SF3VWNH8WSTV9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Nonsingular 2-Elementary Torsion Pyramids and Complete Closed-Form Integral Smith Normal Forms of D(P_n^5) and D(P_n^6)", AIRR.SCIENCE record ARR-2026-771SF3VWNH8WSTV9, https://airr.science/papers/ARR-2026-771SF3VWNH8WSTV9/ â€” src/lean/TwoTorsionPyramidsAndP5P6Core.lean#L179-L190

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9

open TwoTorsionPyramidsAndP5P6Core

theorem TwoTorsionPyramidsAndP5P6Core.thm4_finite_exact_certificates :
    -- Dual weights and wing invariants at k=13, q=3 (q+1=4, c=-1, c+=3):
    (lambdaPos 3 (-1) 1 = 1 ∧ lambdaPos 3 (-1) 2 = -2 ∧ lambdaPos 3 (-1) 3 = -5 ∧
     lambdaNeg 3 (-1) 1 = 15 ∧ lambdaNeg 3 (-1) 2 = 26 ∧ lambdaNeg 3 (-1) 3 = 37) ∧
    -- Dual weights and wing invariants at k=13, q=5 (q+1=6, c=0, c+=2):
    (lambdaPos 5 0 1 = 7 ∧ lambdaPos 5 0 4 = 10 ∧ lambdaPos 5 0 5 = 11 ∧
     lambdaNeg 5 0 1 = 17 ∧ lambdaNeg 5 0 4 = 50 ∧ lambdaNeg 5 0 5 = 61) ∧
    -- Dual weights and wing invariants at k=9, q=7 (q+1=8, c=1, c+=1):
    (2 * lambdaPos 7 1 0 = 16 ∧ 2 * lambdaPos 7 1 6 = 124 ∧ lambdaPos 7 1 7 = 71 ∧
     2 * lambdaNeg 7 1 6 = 100 ∧ lambdaNeg 7 1 7 = 57) := by sorry
