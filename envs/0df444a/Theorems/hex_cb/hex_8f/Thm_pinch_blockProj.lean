-- Prove2me | Theorems.hex_cb.hex_8f.Thm_pinch_blockProj
-- name    : pinch_blockProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:46.16727+00:00
-- url     : https://prove2.me/theorems/cb8fea8d-b2e7-5888-be49-139c90e7e647
-- title:
--   pinch block Proj: pinch block Proj
-- statement:
--   The pinch block Proj construction uses the pinch block Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4077-L4084
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4077-L4084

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

theorem pinch_blockProj (D : F →ₗ[ℂ] F) {w : ℝ} (hw : w ∈ Finset.univ.image (hT.eigenvalues hn))
    (x : F) : pinch hT hn D (blockProj hT hn w x) =
      blockProj hT hn w (D (blockProj hT hn w x)) := by sorry
