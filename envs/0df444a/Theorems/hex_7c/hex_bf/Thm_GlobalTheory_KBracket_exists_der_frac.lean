-- Prove2me | Theorems.hex_7c.hex_bf.Thm_GlobalTheory_KBracket_exists_der_frac
-- name    : GlobalTheory.KBracket.exists_der_frac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:32:20.385713+00:00
-- url     : https://prove2.me/theorems/7cbf49c9-ab43-5332-b2fa-46e74e8ae407
-- title:
--   KBracket: exists der frac
-- statement:
--   The KBracket construction uses the exists der frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerOfCommutingHeatOperatorsRaynaud.lean#L64-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerOfCommutingHeatOperatorsRaynaud.lean#L64-L87

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_9b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalPointOriginSmoothCommGroupSchemeStatement
import Definitions.hex_53.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedGroupPointSameDerivationsStatement
import Definitions.hex_69.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingHeatOperatorsActOnValuesStatement
import Definitions.hex_50.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorsKodairaSpencerFormalPointValuesStatement
import Definitions.hex_80.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorSymbolUniquePrincipalPolarisationStatement
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKodairaSpencerAffineChartOfBasicOpenStatement
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisUniformisedGroupOfRaynaudExtensionStatement
import Definitions.hex_96.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRaynaudExtensionNoetherianLocalStatement
import Definitions.hex_d7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricKodairaSpencerAbelianLocusStatement
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantTangentBasisRaynaudExtension
import Definitions.hex_67.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrimitiveScaling
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermute
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_69.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerOfCommutingHeatOperatorsRaynaud
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KBracket

theorem GlobalTheory.KBracket.exists_der_frac (Ω : Type) [CommRing Ω] [IsDomain Ω] (δ : Derivation ℤ Ω Ω) :
    ∃ δS : Derivation ℤ (FractionRing Ω) (FractionRing Ω),
      ∀ ω, δS (algebraMap Ω (FractionRing Ω) ω) = algebraMap Ω (FractionRing Ω) (δ ω) := by sorry
