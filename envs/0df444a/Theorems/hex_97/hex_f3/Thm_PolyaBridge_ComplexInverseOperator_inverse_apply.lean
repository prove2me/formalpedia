-- Prove2me | Theorems.hex_97.hex_f3.Thm_PolyaBridge_ComplexInverseOperator_inverse_apply
-- name    : PolyaBridge.ComplexInverseOperator.inverse_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:29.506253+00:00
-- url     : https://prove2.me/theorems/97f38f42-0187-55b5-9ee8-b943810e1f87
-- title:
--   Complex Inverse Operator: inverse apply
-- statement:
--   The Complex Inverse Operator construction uses the inverse apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8121-L8129
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8121-L8129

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

theorem PolyaBridge.ComplexInverseOperator.inverse_apply (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (u : (operator K).domain) : K (operator K u) = (u : H) := by sorry
