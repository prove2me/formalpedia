-- Prove2me | Theorems.hex_6f.hex_3d.Thm_UpperTheory_locally_isUnit_or_isUnit_of_span_pair_eq_top
-- name    : UpperTheory.locally_isUnit_or_isUnit_of_span_pair_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:45:11.251579+00:00
-- url     : https://prove2.me/theorems/6f3d1e90-10c9-5aec-ba6c-8203a9387566
-- title:
--   Upper Theory: locally is Unit or is Unit of span pair eq top
-- statement:
--   The Upper Theory construction uses the locally is Unit or is Unit of span pair eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LocallyIsUnitOrIsUnitOfSpanPairEqTop.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LocallyIsUnitOrIsUnitOfSpanPairEqTop.lean#L35-L56

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf

theorem UpperTheory.locally_isUnit_or_isUnit_of_span_pair_eq_top :
    ∀ (T : Scheme.{0}) (a b : Γ(T, ⊤)), Ideal.span {a, b} = ⊤ → Loc T fun V g => IsUnit (g.appTop.hom a) ∨ IsUnit (g.appTop.hom b) := by sorry
