-- Prove2me | Theorems.hex_c4.hex_80.Thm_GlobalTheory_MumRig_exists_common_pull_finite
-- name    : GlobalTheory.MumRig.exists_common_pull_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:17:48.219803+00:00
-- url     : https://prove2.me/theorems/c4802b68-3113-5ec9-b499-2b4a79400023
-- title:
--   Mum Rig: exists common pull finite
-- statement:
--   The Mum Rig construction uses the exists common pull finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonPullFinite.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonPullFinite.lean#L15-L23

import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataPullbackInjectiveLocalHom
import Definitions.hex_34.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFibresCommonPullDegToFieldStatement
import Definitions.hex_7f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCommonPullbackDegenerationDataStatement
import Definitions.hex_bf.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullbackFractionFieldFiniteLocalExtStatement
import Definitions.hex_02.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegOfGenericFiniteNormalExtensionStatement
import Definitions.hex_13.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum

theorem GlobalTheory.MumRig.exists_common_pull_finite : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D₁ D₂ : DegData R (maximalIdeal R)) (W : Type) [CommRing W] [IsDomain W] (φ : R →+* W), Function.Injective φ → ∀ D' : DegPre W, Nonempty (IsPullDeg φ D₁.toPre D') → Nonempty (IsPullDeg φ D₂.toPre D') → ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : IsLocalRing R') (ρ : R →+* R') (D₃ : DegData R' (maximalIdeal R')), FinExt ρ ∧ Nonempty (IsPullDeg ρ D₁.toPre D₃.toPre) ∧ Nonempty (IsPullDeg ρ D₂.toPre D₃.toPre) := by sorry
