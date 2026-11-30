-- Prove2me | Theorems.hex_94.hex_58.Thm_PositivityTheory_Xgn_TensorDomain_exists_point
-- name    : PositivityTheory.Xgn.TensorDomain.exists_point
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:51:58.983388+00:00
-- url     : https://prove2.me/theorems/9458ba6b-1b4a-43f6-9303-84554402cfe6
-- title:
--   Tensor Domain: exists point
-- statement:
--   The Tensor Domain construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L61-L74

import Mathlib
import Definitions.hex_6c.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TensorAlgebraicallyClosedDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TensorDomain
open Polynomial
open scoped IntermediateField

theorem PositivityTheory.Xgn.TensorDomain.exists_point (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[k] k, φ a ≠ 0 := by sorry
