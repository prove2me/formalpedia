-- Prove2me | Theorems.hex_7a.hex_8a.Thm_BN_lambda1_sq_add_lambda2_sq_le
-- name    : BN.lambda1_sq_add_lambda2_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:31:43.467129+00:00
-- url     : https://prove2.me/theorems/7a8a4fdb-9231-5e53-8f21-fb1db4832159
-- title:
--   BN: lambda1 sq add lambda2 sq le
-- statement:
--   Every finite noncomplete simple undirected graph on at least two vertices
--   satisfies `λ₁(G)² + λ₂(G)² ≤ 2 (1 - 1/ω(G)) |E(G)|`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Main.lean#L34-L56
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Main.lean#L34-L56

import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_02.hex_89.Def_BN_Main
set_option autoImplicit true
open BN
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem BN.lambda1_sq_add_lambda2_sq_le
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hG : G ≠ ⊤) :
    lambda1 G ^ 2 + lambda2 G ^ 2 ≤
      2 * (1 - 1 / (G.cliqueNum : ℝ)) * (G.edgeFinset.card : ℝ) := by sorry
