-- Prove2me | Theorems.hex_ad.hex_fa.Thm_PositivityTheory_Xgn_TensorDomain_linearDisjoint_algebraicClosure
-- name    : PositivityTheory.Xgn.TensorDomain.linearDisjoint_algebraicClosure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:51:41.630639+00:00
-- url     : https://prove2.me/theorems/adfa429c-dc2e-5148-bdaf-f9c002af6164
-- title:
--   Tensor Domain: linear Disjoint algebraic Closure
-- statement:
--   The Tensor Domain construction uses the linear Disjoint algebraic Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L32-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L32-L59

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

theorem PositivityTheory.Xgn.TensorDomain.linearDisjoint_algebraicClosure {K Ω L : Type} [Field K] [CharZero K] [Field Ω] [Field L]
    [Algebra K Ω] [Algebra Ω L] [Algebra K L] [IsScalarTower K Ω L]
    (h : ∀ a : Ω, IsAlgebraic K a → a ∈ (algebraMap K Ω).range) :
    (algebraicClosure K L).LinearDisjoint Ω := by sorry
