-- Prove2me | Theorems.hex_73.hex_67.Thm_PolyaBridge_ComplexInverseOperator_partial_ker_eq_bot
-- name    : PolyaBridge.ComplexInverseOperator.partial_ker_eq_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:34.633641+00:00
-- url     : https://prove2.me/theorems/736760a2-a517-52bc-a7ab-338994ae15c6
-- title:
--   Complex Inverse Operator: partial ker eq bot
-- statement:
--   The Complex Inverse Operator construction uses the partial ker eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8104-L8111
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8104-L8111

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

theorem PolyaBridge.ComplexInverseOperator.partial_ker_eq_bot (K : H →L[ℂ] H) (hKinj : Function.Injective K) :
    (K.toLinearMap.toPMap ⊤).toFun.ker = ⊥ := by sorry
