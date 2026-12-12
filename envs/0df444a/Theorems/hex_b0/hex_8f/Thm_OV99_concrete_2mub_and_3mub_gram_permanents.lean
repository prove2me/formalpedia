-- Prove2me | Theorems.hex_b0.hex_8f.Thm_OV99_concrete_2mub_and_3mub_gram_permanents
-- name    : OV99.concrete_2mub_and_3mub_gram_permanents
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:52:43.000103+00:00
-- url     : https://prove2.me/theorems/b08f6103-afa6-599f-b837-3ff7d0a991e3
-- title:
--   Concrete 2mub and 3mub gram permanents: Theorem 30 (Direct Kernel-Checked Exact Matrix Permanents in Z[i]^2!):
-- statement:
--   Theorem 30 (Direct Kernel-Checked Exact Matrix Permanents in Z[i]^2!):
--       Verifies directly from the Z[i]^2 spinors in the Lean 4 kernel:
--         - Qubit 2 MUBs (Square): both Laplace permMat/sumPrincipalPerms and Ryser
--           permRyser/sumPrincipalRyser agree identically (P = 12, S = 32 => R_Fock = 4/3, per/bar_Phi_3 = 9/5);
--         - Qubit 3 MUBs (Octahedron): exact Ryser permRyser/sumPrincipalRyser yield
--           P = 240, S = 864 => R_Fock = 6 - 864/240 = 12/5, per/bar_Phi_5 = 25/13.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV99.concrete_2mub_and_3mub_gram_permanents` from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L2633-L2646

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.concrete_2mub_and_3mub_gram_permanents :
    permMat (gramList mub2Spinors) = ⟨12, 0⟩ ∧
    permRyser (gramList mub2Spinors) = ⟨12, 0⟩ ∧
    sumPrincipalPerms (gramList mub2Spinors) = ⟨32, 0⟩ ∧
    sumPrincipalRyser (gramList mub2Spinors) = ⟨32, 0⟩ ∧
    permRyser (gramList mub3Spinors) = ⟨240, 0⟩ ∧
    sumPrincipalRyser (gramList mub3Spinors) = ⟨864, 0⟩ := by sorry
