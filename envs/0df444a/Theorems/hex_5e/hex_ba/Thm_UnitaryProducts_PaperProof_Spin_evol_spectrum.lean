-- Prove2me | Theorems.hex_5e.hex_ba.Thm_UnitaryProducts_PaperProof_Spin_evol_spectrum
-- name    : UnitaryProducts.PaperProof.Spin.evol_spectrum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:50.105378+00:00
-- url     : https://prove2.me/theorems/5ebab126-bafb-5db6-918b-681d07afe5ea
-- title:
--   Spin: evol spectrum
-- statement:
--   Spectral mapping for a Hermitian matrix exponential, instantiated directly
--   from Mathlib's continuous functional calculus spectral-mapping theorem.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L156-L170
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L156-L170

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

theorem UnitaryProducts.PaperProof.Spin.evol_spectrum {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    spectrum ℂ (evol H t) = (fun z : ℂ ↦ Complex.exp ((-I * t) * z)) '' spectrum ℂ H := by sorry
