-- Prove2me | Theorems.hex_9a.hex_a9.Thm_sum_blockProj
-- name    : sum_blockProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:36.083541+00:00
-- url     : https://prove2.me/theorems/9aa91116-b8f0-568d-82a3-5bb0227baf9d
-- title:
--   sum block Proj: sum block Proj
-- statement:
--   The sum block Proj construction uses the sum block Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4038-L4044
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4038-L4044

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)

theorem sum_blockProj (x : F) :
    ∑ v ∈ Finset.univ.image (hT.eigenvalues hn), blockProj hT hn v x = x := by sorry
