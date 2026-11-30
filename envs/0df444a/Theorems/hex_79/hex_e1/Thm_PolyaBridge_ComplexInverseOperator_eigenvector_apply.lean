-- Prove2me | Theorems.hex_79.hex_e1.Thm_PolyaBridge_ComplexInverseOperator_eigenvector_apply
-- name    : PolyaBridge.ComplexInverseOperator.eigenvector_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:12:25.117136+00:00
-- url     : https://prove2.me/theorems/79e1c8a0-f4d5-5659-81de-ab4b57c41ad2
-- title:
--   Complex Inverse Operator: eigenvector apply
-- statement:
--   A nonzero inverse eigenvalue gives an eigenvalue of the actual partial
--   operator on its genuine domain.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8212-L8223
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8212-L8223

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.ComplexInverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
omit [CompleteSpace H]

theorem PolyaBridge.ComplexInverseOperator.eigenvector_apply (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (μ : ℂ) (hμ : μ ≠ 0) (f : H) (hf : K f = μ • f) :
    operator K ⟨f, eigenvector_mem_domain K μ hμ f hf⟩ = μ⁻¹ • f := by sorry
