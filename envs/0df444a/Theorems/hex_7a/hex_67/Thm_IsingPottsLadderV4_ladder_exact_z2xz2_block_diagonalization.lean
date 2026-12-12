-- Prove2me | Theorems.hex_7a.hex_67.Thm_IsingPottsLadderV4_ladder_exact_z2xz2_block_diagonalization
-- name    : IsingPottsLadderV4.ladder_exact_z2xz2_block_diagonalization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:38:47.48996+00:00
-- url     : https://prove2.me/theorems/7a67b1e9-86b7-5703-aef3-e44205c2c759
-- title:
--   Ladder exact z2xz2 block diagonalization: Theorem 4a (Exact `Z2 × Z2` Block-Diagonalization of the 4×4 2-Leg Ising Ladder Transfer Matrix)
-- statement:
--   Theorem 4a (Exact `Z2 × Z2` Block-Diagonalization of the 4×4 2-Leg Ising Ladder Transfer Matrix).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.ladder_exact_z2xz2_block_diagonalization` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L843-L854

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.ladder_exact_z2xz2_block_diagonalization (x s : Int) (i j : Fin 4) :
    mat4MulEntry (fun r c => symBasis c r) (mat4MulEntry (ladderEntry x s) symBasis) i j =
    ladderBlockDiag x s i j := by sorry
