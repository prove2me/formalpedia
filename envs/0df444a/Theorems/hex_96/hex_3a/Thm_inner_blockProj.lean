-- Prove2me | Theorems.hex_96.hex_3a.Thm_inner_blockProj
-- name    : inner_blockProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:11:01.678511+00:00
-- url     : https://prove2.me/theorems/963a40d4-57ec-5e38-b695-003292c64fb7
-- title:
--   inner block Proj: inner block Proj
-- statement:
--   The inner block Proj construction uses the inner block Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4010-L4016
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4010-L4016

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

theorem inner_blockProj (v : ℝ) (j : Fin n) (x : F) :
    ⟪hT.eigenvectorBasis hn j, blockProj hT hn v x⟫_ℂ =
      if hT.eigenvalues hn j = v then ⟪hT.eigenvectorBasis hn j, x⟫_ℂ else 0 := by sorry
