-- Prove2me | Theorems.hex_9b.hex_5c.Thm_UnitaryProducts_PaperProof_Spin_family_rotated
-- name    : UnitaryProducts.PaperProof.Spin.family_rotated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:49.288151+00:00
-- url     : https://prove2.me/theorems/9b5c1d0c-9e94-5b8b-b7c2-266eb5fad054
-- title:
--   Spin: family rotated
-- statement:
--   The cosine-sine coordinates used in the computation are exactly the
--   rotated-X Hamiltonian stated in Example 5.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L249-L253
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L249-L253

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.family_rotated (ω θ s : ℝ) :
    family ω θ s = (ω / 2 : ℝ) •
      (evol Z (θ * s / 2) * X * evol Z (-(θ * s / 2))) := by sorry
