-- Prove2me | Theorems.hex_af.hex_55.Thm_PolyaBridge_CoerciveForm_associatedOperator_closed
-- name    : PolyaBridge.CoerciveForm.associatedOperator_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:03:58.081355+00:00
-- url     : https://prove2.me/theorems/af5597e7-94c2-4b26-ad00-faef2221b83c
-- title:
--   Coercive Form: associated Operator closed
-- statement:
--   The Coercive Form construction uses the associated Operator closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5214-L5217
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5214-L5217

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
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem PolyaBridge.CoerciveForm.associatedOperator_closed (J : V →L[ℝ] H) (hJdense : DenseRange J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hBsym : ∀ u v, B u v = B v u) : (associatedOperator J B hB).IsClosed := by sorry
