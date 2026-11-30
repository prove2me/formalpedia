-- Prove2me | Theorems.hex_ae.hex_d4.Thm_BN_adjMatrix_eq_zero_on_nonedge_pair
-- name    : BN.adjMatrix_eq_zero_on_nonedge_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:35.774139+00:00
-- url     : https://prove2.me/theorems/aed40fe4-a117-59ee-9f69-ddb785937898
-- title:
--   BN: adj Matrix eq zero on nonedge pair
-- statement:
--   The principal 2x2 submatrix of the adjacency matrix on a nonedge is
--   identically zero.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L33-L46
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L33-L46

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem BN.adjMatrix_eq_zero_on_nonedge_pair {i j : V} (hij : i ≠ j) (hna : ¬ G.Adj i j)
    {a b : V} (ha : a ∈ ({i, j} : Finset V)) (hb : b ∈ ({i, j} : Finset V)) :
    G.adjMatrix ℝ a b = 0 := by sorry
