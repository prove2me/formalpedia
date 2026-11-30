-- Prove2me | Theorems.hex_ad.hex_40.Thm_PolyaBridge_InverseOperator_inverse_eigen_of_operator_eigen
-- name    : PolyaBridge.InverseOperator.inverse_eigen_of_operator_eigen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:05:02.438033+00:00
-- url     : https://prove2.me/theorems/ad40d4aa-3f11-46ed-948e-4d3c6d784336
-- title:
--   Inverse Operator: inverse eigen of operator eigen
-- statement:
--   Conversely every nonzero eigenvalue of the partial operator gives its
--   reciprocal as an eigenvalue of the bounded inverse.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4989-L4996
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4989-L4996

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
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
omit [CompleteSpace H]

theorem PolyaBridge.InverseOperator.inverse_eigen_of_operator_eigen (K : H →L[ℝ] H)
    (hKinj : Function.Injective K) (lam : ℝ) (hlam : lam ≠ 0)
    (u : (operator K).domain) (hu : operator K u = lam • (u : H)) :
    K (u : H) = lam⁻¹ • (u : H) := by sorry
