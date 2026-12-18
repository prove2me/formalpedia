-- Prove2me | Theorems.hex_b6.hex_89.Thm_GlobalTheory_UMinTop_exists_baseRing_away
-- name    : GlobalTheory.UMinTop.exists_baseRing_away
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:49:46.844126+00:00
-- url     : https://prove2.me/theorems/b68953c6-2c05-50eb-9737-8f810e713484
-- title:
--   UMin Top: exists base Ring away
-- statement:
--   The UMin Top construction uses the exists base Ring away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIntegralCompactificationExistsViaTheta.lean#L24-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIntegralCompactificationExistsViaTheta.lean#L24-L52

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_fa.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTripleFibrePrincipallyPolarisedDimensio
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointExtendsAlongThetaMapStatement
import Definitions.hex_08.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapAbelianSchemeNormalCharZeroBaseStatement
import Definitions.hex_72.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapPullO1PowerStatement
import Definitions.hex_c8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapFiniteGeometricFibresOfLargeLevelStatement
import Definitions.hex_5c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsProjectivelyIntegralNormalModelsStatement
import Definitions.hex_11.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliSchemeCoefficientFieldNormalNoetherianSepaStatement
import Definitions.hex_ee.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteNormalNormalisationProjectiveSpaceArithStatement
import Definitions.hex_0b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionDenseGenericFibreNormalisationStatement
import Definitions.hex_f7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOverProjectiveSpaceProjectiveAmpleTwist
import Definitions.hex_d9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMorphismValuativeLiftingNormalDomainStatement
import Definitions.hex_f8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralCompactificationExistsViaTheta
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UMinTop

theorem GlobalTheory.UMinTop.exists_baseRing_away (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) (N : ℤ) (hN : N ≠ 0) :
    ∃ (o : Type) (_ : CommRing o) (b : o →+* F), Function.Injective b ∧ IsDedekindDomain o ∧ Algebra.FiniteType ℤ o ∧
      IsUnit (N : o) ∧ ∀ x : F, ∃ a d : o, b d ≠ 0 ∧ x * b d = b a := by sorry
