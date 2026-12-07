-- Prove2me | Theorems.hex_c6.hex_b6.Thm_GlobalTheory_IdealTorsion_exists_act_pow_stable
-- name    : GlobalTheory.IdealTorsion.exists_act_pow_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:39:30.308859+00:00
-- url     : https://prove2.me/theorems/c6b6017a-7fe7-598b-9fc2-4b33e69b3241
-- title:
--   Ideal Torsion: exists act pow stable
-- statement:
--   The Ideal Torsion construction uses the exists act pow stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfKillsIdealPowerTorsionSemiAbelian.lean#L36-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfKillsIdealPowerTorsionSemiAbelian.lean#L36-L65

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedStableSubgroupSemiAbelianNoTorsionStatement
import Definitions.hex_33.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfKillsIdealPowerTorsionSemiAbelian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Topology TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
open GlobalTheory GlobalTheory.IdealTorsion
open RationalPoint GlobalTheory.TorsionDense
open scoped nonZeroDivisors

theorem GlobalTheory.IdealTorsion.exists_act_pow_stable {k : Type} [Field k] [IsAlgClosed k] {O : Type} [CommRing O]
    (G : Over (Sp k)) [GrpObj G]
    [IsCommMonObj G] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] (act : OAct O G) (π : O)
    (K : Subgroup (𝟙_ (Over (Sp k)) ⟶ G)) (Z : Set G.left) (hZ : IsClosed Z)
    (hK : ∀ x, x ∈ K ↔ Set.range x.left ⊆ Z) (hKs : ∀ x ∈ K, x ≫ act.act π ∈ K) :
    ∃ a : ℕ, ∀ x ∈ K, ∃ y ∈ K, y ≫ act.act (π ^ (a + 1)) = x ≫ act.act (π ^ a) := by sorry
