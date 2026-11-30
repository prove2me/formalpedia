-- Prove2me | Theorems.hex_62.hex_69.Thm_blockProj_pinch
-- name    : blockProj_pinch
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:44.350255+00:00
-- url     : https://prove2.me/theorems/6269b646-f1e9-5932-b8fe-26284e1ae6f5
-- title:
--   block Proj pinch: block Proj pinch
-- statement:
--   The block Proj pinch construction uses the block Proj pinch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4068-L4075
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4068-L4075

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

theorem blockProj_pinch (D : F →ₗ[ℂ] F) {w : ℝ} (hw : w ∈ Finset.univ.image (hT.eigenvalues hn))
    (x : F) : blockProj hT hn w (pinch hT hn D x) =
      blockProj hT hn w (D (blockProj hT hn w x)) := by sorry
