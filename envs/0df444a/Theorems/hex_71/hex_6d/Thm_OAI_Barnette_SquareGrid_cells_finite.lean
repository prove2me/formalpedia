-- Prove2me | Theorems.hex_71.hex_6d.Thm_OAI_Barnette_SquareGrid_cells_finite
-- name    : OAI.Barnette.SquareGrid.cells_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T03:14:19.577238+00:00
-- url     : https://prove2.me/theorems/716d53f8-b85e-45f5-9a84-3c1e0976c5c5
-- title:
--   A compact planar set meets only finitely many square cells
-- statement:
--   For $\delta>0$ and $z=(z_1,z_2)\in\mathbb{Z}^2$, the closed square cell of side $\delta$ indexed by $z$ is
--   $$C_\delta(z)=[\delta z_1,\delta(z_1+1)]\times[\delta z_2,\delta(z_2+1)]\subseteq\mathbb{R}^2 .$$ For $K\subseteq\mathbb{R}^2$ let
--   $$\operatorname{cells}_\delta(K)=\{z\in\mathbb{Z}^2:\ C_\delta(z)\cap K\neq\varnothing\}$$
--   be the set of indices of cells meeting $K$.
--
--   **Theorem.** Let $\delta>0$ and let $K\subseteq\mathbb{R}^2$ be compact. Then
--
--   $$
--   \operatorname{cells}_\delta(K)\ \text{is a finite subset of}\ \mathbb{Z}^2 .
--   $$
--
--   Finiteness is what allows a compact piece of a plane drawing to be replaced by a finite set of lattice points, so that a plane graph can be modelled inside a finite part of the square grid.
--
--   **Formalization Note** The set of cells is `SquareGrid.cells δ K : Set (ℤ × ℤ)` and finiteness is `Set.Finite`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/Hamiltonian/SquareGrid.lean#L64-L77

import Mathlib
import Definitions.hex_cb.hex_54.Def_BarnetteHamiltonian
import Definitions.hex_bd.hex_87.Def_OAI_Combinatorics_Hamiltonian_Network
import Definitions.hex_e7.hex_56.Def_OAI_Combinatorics_Hamiltonian_CutSpaces
import Definitions.hex_c6.hex_23.Def_OAI_Combinatorics_Hamiltonian_FlowCircuits
import Definitions.hex_83.hex_82.Def_OAI_Combinatorics_Hamiltonian_Bonds
import Definitions.hex_7f.hex_4e.Def_OAI_Combinatorics_Hamiltonian_Quotients
import Definitions.hex_2d.hex_92.Def_OAI_Combinatorics_Hamiltonian_DiskRegions
import Definitions.hex_39.hex_ba.Def_OAI_Combinatorics_Hamiltonian_StateDisk
import Definitions.hex_e7.hex_40.Def_OAI_Combinatorics_Hamiltonian_Circulation
import Definitions.hex_ea.hex_dc.Def_OAI_Combinatorics_Hamiltonian_TriangleSystem
import Definitions.hex_08.hex_4a.Def_OAI_Combinatorics_Hamiltonian_ColoredDual
import Definitions.hex_e6.hex_f7.Def_OAI_Combinatorics_Hamiltonian_CycleReversal
import Definitions.hex_f0.hex_88.Def_OAI_Combinatorics_Hamiltonian_PairPhases
import Definitions.hex_93.hex_5f.Def_OAI_Combinatorics_Hamiltonian_PairPolynomials
import Definitions.hex_f3.hex_3f.Def_OAI_Combinatorics_Hamiltonian_Forest
import Definitions.hex_1d.hex_7f.Def_OAI_Combinatorics_Hamiltonian_Contraction
import Definitions.hex_94.hex_12.Def_OAI_Combinatorics_Hamiltonian_MinorDuality
import Definitions.hex_35.hex_5b.Def_OAI_Combinatorics_Hamiltonian_BMatching
import Definitions.hex_f2.hex_62.Def_OAI_Combinatorics_Hamiltonian_Matching
import Definitions.hex_9b.hex_e7.Def_OAI_Combinatorics_Hamiltonian_ForestMatching
import Definitions.hex_20.hex_71.Def_OAI_Combinatorics_Hamiltonian_ThreeCuts
import Definitions.hex_ef.hex_68.Def_OAI_Combinatorics_Hamiltonian_Gluing
import Definitions.hex_8c.hex_b0.Def_OAI_Combinatorics_Hamiltonian_Traces
import Definitions.hex_a2.hex_d9.Def_OAI_Combinatorics_Hamiltonian_SquareGrid

open OAI OAI.Barnette OAI.Barnette.SquareGrid

theorem OAI.Barnette.SquareGrid.cells_finite {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) : (cells δ K).Finite := by sorry
