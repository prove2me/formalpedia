-- Prove2me | Theorems.hex_8c.hex_16.Thm_KKP_witnessPlane_compression
-- name    : KKP.witnessPlane_compression
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:30.666518+00:00
-- url     : https://prove2.me/theorems/8c16c56c-f148-5d84-a355-58b86a0b4ca5
-- title:
--   KKP: witness Plane compression
-- statement:
--   Exact entries of the compression of the actual adjacency matrix.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L85-L119
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L85-L119

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.witnessPlane_compression (s : ℕ) (hs : 3 ≤ s) :
    (witnessPlane s)ᵀ * (bridgeGraph s).adjMatrix ℝ * witnessPlane s =
      !![2 * (s : ℝ), compressionOffDiagonal s;
         compressionOffDiagonal s, (114 * (s : ℝ) - 6) / (37 * (s : ℝ) - 1)] := by sorry
