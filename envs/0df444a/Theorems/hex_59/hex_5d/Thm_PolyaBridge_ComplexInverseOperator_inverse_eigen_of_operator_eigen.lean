-- Prove2me | Theorems.hex_59.hex_5d.Thm_PolyaBridge_ComplexInverseOperator_inverse_eigen_of_operator_eigen
-- name    : PolyaBridge.ComplexInverseOperator.inverse_eigen_of_operator_eigen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:22.570958+00:00
-- url     : https://prove2.me/theorems/595d3816-8c41-52c0-bd56-76880981d887
-- title:
--   Complex Inverse Operator: inverse eigen of operator eigen
-- statement:
--   Conversely every nonzero eigenvalue of the partial operator gives its
--   reciprocal as an eigenvalue of the bounded inverse.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8228-L8235
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8228-L8235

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

theorem PolyaBridge.ComplexInverseOperator.inverse_eigen_of_operator_eigen (K : H →L[ℂ] H)
    (hKinj : Function.Injective K) (lam : ℂ) (hlam : lam ≠ 0)
    (u : (operator K).domain) (hu : operator K u = lam • (u : H)) :
    K (u : H) = lam⁻¹ • (u : H) := by sorry
