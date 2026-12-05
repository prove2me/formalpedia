-- Prove2me | Theorems.hex_55.hex_90.Thm_GlobalTheory_T_exists_ringAction_torus_and_abelian_quotient
-- name    : GlobalTheory.T.exists_ringAction_torus_and_abelian_quotient
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:31:35.244237+00:00
-- url     : https://prove2.me/theorems/55901716-b759-5861-a25f-c90eeeac3bb5
-- title:
--   T: exists ring Action torus and abelian quotient
-- statement:
--   The T construction uses the exists ring Action torus and abelian quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingActionTorusAndAbelianQuotientStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingActionTorusAndAbelianQuotientStatement.lean#L9-L10

import Mathlib
import Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionTorusAndAbelianQuotient
import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_b9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionTorusAndAbelianQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ringAction_torus_and_abelian_quotient : ∀ (O : Type) [CommRing O] (k : Type) [Field k] [IsAlgClosed k] (G : Over (Sp k)) [GrpObj G] (act : OAct O G), IsSemiAbelian G → ∀ (T : TorusExtension G), letI := T.addCommGroup; letI := T.grpB; ∃ (actB : OAct O T.B) (actT : OAct O (splitTorus (Sp k) T.X)), (∀ a, T.q ≫ actB.act a = act.act a ≫ T.q) ∧ (∀ a, actT.act a ≫ T.i = T.i ≫ act.act a) := by sorry
