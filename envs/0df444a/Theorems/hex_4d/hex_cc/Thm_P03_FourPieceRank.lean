-- Prove2me | Theorems.hex_4d.hex_cc.Thm_P03_FourPieceRank
-- name    : P03_FourPieceRank
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:22:50.83224+00:00
-- url     : https://prove2.me/theorems/4dcc18f6-f2f6-554c-9218-e49e2ed53cc4
-- title:
--   Four zero-diagonal matrices of rank at most two reconstruct the explicit binary matrix
-- statement:
--   Send false to 0 and true to 1 in ZMod 2. For the specific tables b0, b1, b2, b3 in P03FourPieces, the embedded matrices equal the products with respective column and row pairs (u0,u1; v0,w), (u1,u2; v1 XOR w,v2), (u3,u4; v3,w), (u4,u5; v4 XOR w,v5). Each product is a 34 by 2 matrix times a 2 by 34 matrix. Each embedded piece has Matrix.rank at most two and every diagonal entry zero. Their matrix sum equals the entrywise embedding of orig. This does not assert optimality or rule out three pieces.
-- source:
--   The public P03_FourPieceWitness supplies the concrete Boolean diagonals and reconstruction. The rank bounds follow from explicit matrix factorizations, Matrix.rank_mul_le_left and Matrix.rank_le_width.

import Definitions.hex_27.hex_77.Def_P03_FourPieceRankModel

theorem P03_FourPieceRank : P03FourPieceRank.Statement := by sorry
