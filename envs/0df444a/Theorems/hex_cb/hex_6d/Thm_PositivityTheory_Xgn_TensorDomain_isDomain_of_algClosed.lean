-- Prove2me | Theorems.hex_cb.hex_6d.Thm_PositivityTheory_Xgn_TensorDomain_isDomain_of_algClosed
-- name    : PositivityTheory.Xgn.TensorDomain.isDomain_of_algClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:51:52.718577+00:00
-- url     : https://prove2.me/theorems/cb6de435-a8d3-466b-b1bb-94ab07f36dc1
-- title:
--   Tensor Domain: is Domain of alg Closed
-- statement:
--   The Tensor Domain construction uses the is Domain of alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L143-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L143-L174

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

theorem PositivityTheory.Xgn.TensorDomain.isDomain_of_algClosed {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L]
    [Algebra K F] [CharZero K] (h : ∀ a : F, IsAlgebraic K a → a ∈ (algebraMap K F).range) :
    IsDomain (L ⊗[K] F) := by sorry
