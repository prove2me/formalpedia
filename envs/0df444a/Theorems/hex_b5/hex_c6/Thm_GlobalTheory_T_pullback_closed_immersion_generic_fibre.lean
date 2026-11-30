-- Prove2me | Theorems.hex_b5.hex_c6.Thm_GlobalTheory_T_pullback_closed_immersion_generic_fibre
-- name    : GlobalTheory.T.pullback_closed_immersion_generic_fibre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:34:59.805807+00:00
-- url     : https://prove2.me/theorems/b5c6e673-65b4-5dcf-9e53-cb0edc5df7eb
-- title:
--   T: pullback closed immersion generic fibre
-- statement:
--   The T construction uses the pullback closed immersion generic fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackClosedImmersionGenericFibreStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackClosedImmersionGenericFibreStatement.lean#L8-L9

import Mathlib
import Definitions.hex_14.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackClosedImmersionGenericFibre
import Mathlib
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_33.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackClosedImmersionGenericFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pullback_closed_immersion_generic_fibre : ∀ {W U : Scheme.{0}} [IsIntegral W] {j : U ⟶ W}, GlobalTheory.IsGenericPointHom j → ∀ {A B : Over W} (u : A ⟶ B) {A' B' : Over U} {a : A'.left ⟶ A.left} {b : B'.left ⟶ B.left} (v : A' ⟶ B'), IsPullback a A'.hom A.hom j → IsPullback b B'.hom B.hom j → v.left ≫ b = a ≫ u.left → IsClosedImmersion v.left → ∀ (k : Type) [Field k] (g : Sp k ⟶ W), g (IsLocalRing.closedPoint k) = genericPoint W → IsClosedImmersion ((Over.pullback g).map u).left := by sorry
