-- Prove2me | Theorems.hex_d8.hex_2c.Thm_GlobalTheory_SS_MaxUnr_exists_fractionField
-- name    : GlobalTheory.SS.MaxUnr.exists_fractionField
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:41:30.883134+00:00
-- url     : https://prove2.me/theorems/d82cb1c1-cca2-5ad8-8213-133fe0d0c869
-- title:
--   Max Unr: exists fraction Field
-- statement:
--   The Max Unr construction uses the exists fraction Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMaxUnramifiedFrobeniusTame.lean#L394-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMaxUnramifiedFrobeniusTame.lean#L394-L410

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial

theorem GlobalTheory.SS.MaxUnr.exists_fractionField {V : Type} (K : Type) {Ω : Type} (R : Type) [CommRing V] [IsDomain V] [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] [Algebra K Ω] [Algebra V Ω] [IsScalarTower V K Ω] [CommRing R] [IsDomain R] [Algebra V R]
    [Algebra R Ω] [IsScalarTower V R Ω] [FaithfulSMul V R] [FaithfulSMul R Ω] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra R F) (_ : IsFractionRing R F) (_ : Algebra F Ω)
      (_ : Algebra K F), IsScalarTower R F Ω ∧ IsScalarTower K F Ω := by sorry
