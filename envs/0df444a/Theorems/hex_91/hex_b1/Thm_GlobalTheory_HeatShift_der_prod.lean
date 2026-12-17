-- Prove2me | Theorems.hex_91.hex_b1.Thm_GlobalTheory_HeatShift_der_prod
-- name    : GlobalTheory.HeatShift.der_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:57:19.784961+00:00
-- url     : https://prove2.me/theorems/91b1db88-f433-5e88-a43f-f566a6dd3500
-- title:
--   Heat Shift: der prod
-- statement:
--   The Heat Shift construction uses the der prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaShiftFourierTermTranslationGauge.lean#L72-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaShiftFourierTermTranslationGauge.lean#L72-L88

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorPeriodDefectIsCocycle
import Definitions.hex_24.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialPeriodUnitPartGeneratorStatement
import Definitions.hex_b1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRaynaudPointUnitPartCoordinatesStatement
import Definitions.hex_af.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRaynaudGaugeGeneratorWeightNegStatement
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudSectionIdentityOfGenericFibreStatement
import Definitions.hex_d3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatEpiLiftRaynaudExtensionFractionPointStatement
import Definitions.hex_af.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudShiftUnitIdentityFractionFieldStatement
import Definitions.hex_70.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaShiftFourierTermTranslationGauge
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.HeatShift

theorem GlobalTheory.HeatShift.der_prod {R : Type} [CommRing R] {m : ℕ} (D : Derivation ℤ R R) (t d : Fin m → R) (hd : ∀ i, D (t i) = d i * t i)
    (N : Fin m → ℕ) : D (∏ i, t i ^ N i) = (∑ i, (N i : R) * d i) * ∏ i, t i ^ N i := by sorry
