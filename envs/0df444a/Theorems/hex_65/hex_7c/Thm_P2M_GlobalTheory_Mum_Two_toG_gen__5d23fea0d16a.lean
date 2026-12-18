-- Prove2me | Theorems.hex_65.hex_7c.Thm_P2M_GlobalTheory_Mum_Two_toG_gen__5d23fea0d16a
-- name    : P2M_GlobalTheory_Mum_Two_toG_gen__5d23fea0d16a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:34:20.286485+00:00
-- url     : https://prove2.me/theorems/657cb216-6baa-5165-bb6d-6f3a46703440
-- title:
--   P2 M Global Theory Mum Two to G gen  5d23fea0d16a: P2 M Global Theory Mum Two to G gen  5d23fea0d16a
-- statement:
--   The P2 M Global Theory Mum Two to G gen  5d23fea0d16a construction uses the P2 M Global Theory Mum Two to G gen  5d23fea0d16a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgClosedFieldTorsionMapsCommuteHom.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgClosedFieldTorsionMapsCommuteHom.lean#L29-L39

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationAdjointEndomorphismsCommute
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvrStatement
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointActionPullbackDataStatement
import Definitions.hex_6f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinatesCompareNormalisedGeneratorsStatement
import Definitions.hex_4f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitTorsionPointMapCommutesCharInjectiveHomStatement
import Definitions.hex_e8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomPullbackMapsStatement
import Definitions.hex_d6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgClosedFieldTorsionMapsCommuteHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory.Balanced
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D₁ D₂ : DegData R I}
  {A₁ A₂ : PolAV (Sp (FractionRing R))} {G₁ G₂ : Over (Sp R)} [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂]
  [IsCommMonObj G₂] {U₁ : UnifPre I D₁ A₁ G₁} {U₂ : UnifPre I D₂ A₂ G₂}

theorem P2M_GlobalTheory_Mum_Two_toG_gen__5d23fea0d16a {a : G₁ ⟶ G₂} {c : A₁.A ⟶ A₂.A} (hc : Gen₀ U₁ U₂ a c) {F : Type} [Field F]
    [Algebra (FractionRing R) F] (x : TFK (R := R) F ⟶ A₁.A) : toG U₂ (x ≫ c) = toG U₁ x ≫ a.left := by sorry

alias «GlobalTheory».«Mum».«Two».«toG_gen₀» := P2M_GlobalTheory_Mum_Two_toG_gen__5d23fea0d16a
