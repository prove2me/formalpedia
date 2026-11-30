-- Prove2me | Theorems.hex_aa.hex_56.Thm_PolyaBridge_ComplexInverseOperator_closed
-- name    : PolyaBridge.ComplexInverseOperator.closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:43:29.72274+00:00
-- url     : https://prove2.me/theorems/aa567fec-3a6e-5fb8-81fc-01cd2270230f
-- title:
--   Complex Inverse Operator: closed
-- statement:
--   The Complex Inverse Operator construction uses the closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8188-L8190
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8188-L8190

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

theorem PolyaBridge.ComplexInverseOperator.closed (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K) : (operator K).IsClosed := by sorry
