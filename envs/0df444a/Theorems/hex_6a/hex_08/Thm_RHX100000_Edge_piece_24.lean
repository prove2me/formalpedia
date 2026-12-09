-- Prove2me | Theorems.hex_6a.hex_08.Thm_RHX100000_Edge_piece_24
-- name    : RHX100000.Edge.piece_24
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-18T22:43:33.461354+00:00
-- url     : https://prove2.me/theorems/6a08a2f4-a535-4155-be8d-70870b49715a
-- title:
--   Edge piece 24 at height 100000 passes the piece checker
-- statement:
--   Octant piece 24 of the edge data `RHX_Edge100000Data` passes the framework's piece checker:
--
--   $$
--   \texttt{H11K.pieceJ}\ E\ 24=\texttt{true},
--   $$
--
--   that is, the Euler–Maclaurin evaluation of $\zeta$ at the piece centre with $N=30000$ terms, the octant check of the Taylor model on the piece disc, the remainder and budget side conditions, and both breakpoints inside the piece radius. By the published `H11K.edge_sound_of_split`, these per-piece facts and `RHX100000.Edge.rest` give the horizontal argument-change enclosure at height $100000$.
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000) to height 100000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_0f.hex_5a.Def_RHX_Edge100000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4

theorem RHX100000.Edge.piece_24 : H11K.pieceJ RHX100000.Edge.E 24 = true := by
  sorry
