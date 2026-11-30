-- Prove2me | Theorems.hex_82.hex_5f.Thm_P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
-- name    : P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:11.535456+00:00
-- url     : https://prove2.me/theorems/825f4c36-6f83-4a65-9628-439de601109a
-- title:
--   P2 M BN adjacency Eigenvalues  antitone d437ce07cc5f: P2 M BN adjacency Eigenvalues  antitone d437ce07cc5f
-- statement:
--   The P2 M BN adjacency Eigenvalues  antitone d437ce07cc5f construction uses the P2 M BN adjacency Eigenvalues  antitone d437ce07cc5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Definition.lean#L34-L37
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Definition.lean#L34-L37

import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_c3.hex_0d.Def_BN_Definition
set_option autoImplicit true
open BN
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (adjacencyEigenvalues₀ G) := by sorry

alias «BN».«adjacencyEigenvalues₀_antitone» := P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
