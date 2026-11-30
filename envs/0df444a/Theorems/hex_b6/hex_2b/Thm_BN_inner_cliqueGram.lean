-- Prove2me | Theorems.hex_b6.hex_2b.Thm_BN_inner_cliqueGram
-- name    : BN.inner_cliqueGram
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:23:28.634595+00:00
-- url     : https://prove2.me/theorems/b62bd07d-7083-5bb3-9057-78f7b4fc8a09
-- title:
--   BN: inner clique Gram
-- statement:
--   **CG09.** The clique Gram matrix has Frobenius mass `s.card`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L455-L469
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L455-L469

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem BN.inner_cliqueGram {s : Finset V} (hne : s.Nonempty) :
    inner (cliqueGram s) (cliqueGram s) = s.card := by sorry
