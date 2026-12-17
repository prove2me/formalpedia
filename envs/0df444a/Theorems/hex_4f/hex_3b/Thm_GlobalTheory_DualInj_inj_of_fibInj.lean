-- Prove2me | Theorems.hex_4f.hex_3b.Thm_GlobalTheory_DualInj_inj_of_fibInj
-- name    : GlobalTheory.DualInj.inj_of_fibInj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:02:16.763186+00:00
-- url     : https://prove2.me/theorems/4f3bdbde-3c6b-50ff-b7ad-fb292b8d21b1
-- title:
--   Dual Inj: inj of fib Inj
-- statement:
--   The Dual Inj construction uses the inj of fib Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleFamilyParamInjectiveOfGeomFiberInjecti.lean#L56-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleFamilyParamInjectiveOfGeomFiberInjecti.lean#L56-L118

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_ae.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeAdditiveFamiliesAgreeStatement
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_a8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyParamInjectiveOfGeomFiberInjecti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualInj

theorem GlobalTheory.DualInj.inj_of_fibInj : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A],
    IsAbelianScheme A → ∀ (U : Over (Sp R)) (M : LB (A ⊗ U).left), LocallyOfFiniteType U.hom → Fam A M →
      FibInj A M → Inj A M := by sorry
