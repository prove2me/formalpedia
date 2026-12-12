-- Prove2me | Theorems.hex_a8.hex_9b.Thm_GlobalTheory_SpreadTheta_exists_base
-- name    : GlobalTheory.SpreadTheta.exists_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:07:31.613953+00:00
-- url     : https://prove2.me/theorems/a89b9b5b-1e11-5c1d-bef5-4e3f30d9fa2b
-- title:
--   Spread Theta: exists base
-- statement:
--   The Spread Theta construction uses the exists base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSystemSpreadOfLevelFractionField.lean#L33-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSystemSpreadOfLevelFractionField.lean#L33-L77

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Definitions.hex_cd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFractionRingOfForallDiv
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_f7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullCongr
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Definitions.hex_a6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemSpreadOfLevelFractionField
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_Ex_UnitNorm_exists_base
import Theorems.hex_61.hex_1c.Thm_GlobalTheory_Ex_UnitVal_exists_base
import Theorems.hex_1b.hex_23.Thm_GlobalTheory_ZM_CycBase_exists_base
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SpreadTheta
open GlobalTheory.ThetaDescent GlobalTheory.SymLevelDescent
open NumberField

theorem GlobalTheory.SpreadTheta.exists_base (R₁ : Type) [CommRing R₁] [IsDomain R₁] [CharZero R₁] (n m : ℕ) [NeZero n] [NeZero m]
    (hu : IsUnit (n : R₁)) (ζ : R₁) (hζ : IsPrimitiveRoot ζ m) :
    ∃ (o : Type) (_ : CommRing o) (b : o →+* R₁) (ze : oˣ), IsDedekindDomain o ∧ Algebra.FiniteType ℤ o ∧
      Function.Injective b ∧ IsUnit (n : o) ∧ b ze = ζ := by sorry
