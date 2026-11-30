-- Prove2me | Theorems.hex_ce.hex_f2.Thm_PositivityTheory_Xgn_TensorDomain_natDegree_minpoly_eq
-- name    : PositivityTheory.Xgn.TensorDomain.natDegree_minpoly_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:51:58.642977+00:00
-- url     : https://prove2.me/theorems/cef2293a-d57f-4547-8017-4489a3da0189
-- title:
--   Tensor Domain: nat Degree minpoly eq
-- statement:
--   The Tensor Domain construction uses the nat Degree minpoly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L9-L30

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

theorem PositivityTheory.Xgn.TensorDomain.natDegree_minpoly_eq {k F A : Type} [Field k] [Field F] [Field A] [Algebra k F]
    [Algebra F A] [Algebra k A] [IsScalarTower k F A]
    (h : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range)
    {θ : A} (hθ : IsIntegral k θ) : (minpoly F θ).natDegree = (minpoly k θ).natDegree := by sorry
