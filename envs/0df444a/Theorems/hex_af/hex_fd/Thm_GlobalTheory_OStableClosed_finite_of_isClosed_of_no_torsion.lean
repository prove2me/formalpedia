-- Prove2me | Theorems.hex_af.hex_fd.Thm_GlobalTheory_OStableClosed_finite_of_isClosed_of_no_torsion
-- name    : GlobalTheory.OStableClosed.finite_of_isClosed_of_no_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:11:48.342624+00:00
-- url     : https://prove2.me/theorems/affd8338-fabb-5348-9561-2b23b9dc75ff
-- title:
--   OStable Closed: finite of is Closed of no torsion
-- statement:
--   The OStable Closed construction uses the finite of is Closed of no torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClosedStableSubgroupSemiAbelianNoTorsion.lean#L13-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClosedStableSubgroupSemiAbelianNoTorsion.lean#L13-L100

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_b9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionTorusAndAbelianQuotientStatement
import Definitions.hex_2e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedTorusSubgroupWithoutPiTorsionStatement
import Definitions.hex_b6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedRingStableSubgroupAbelianNoTorsionStatement
import Definitions.hex_cd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedStableSubgroupSemiAbelianNoTorsion
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_OStableAbelian_finite_of_isClosed_of_no_torsion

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
open GlobalTheory GlobalTheory.OStableClosed
open GlobalTheory.RationalPoint

theorem GlobalTheory.OStableClosed.finite_of_isClosed_of_no_torsion : ∀ (E : Type) [Field E] [NumberField E] (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (G : Over (Sp k)) [GrpObj G] (act : OAct (𝓞 E) G) (π : 𝓞 E), IsSemiAbelian G → π ≠ 0 → ¬ IsUnit π → ∀ (C : Subgroup (𝟙_ (Over (Sp k)) ⟶ G)) (Z : Set G.left), IsClosed Z → (∀ x, x ∈ C ↔ Set.range x.left ⊆ Z) → (∀ (a : 𝓞 E), ∀ x ∈ C, x ≫ act.act a ∈ C) → (∀ x ∈ C, x ≫ act.act π = 1 → x = 1) → Finite C := by sorry
