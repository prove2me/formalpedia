-- Prove2me | Theorems.hex_5c.hex_6f.Thm_GlobalTheory_Relabel_exists_has
-- name    : GlobalTheory.Relabel.exists_has
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:46:58.86771+00:00
-- url     : https://prove2.me/theorems/5c6f3b18-8631-5f32-ac69-09f4babb36be
-- title:
--   Relabel: exists has
-- statement:
--   The Relabel construction uses the exists has property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PowerSeriesAlgebraicClosureCompatible.lean#L133-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PowerSeriesAlgebraicClosureCompatible.lean#L133-L212

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExtStatement
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_52.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionCoordinatesEqDegenerationSeriesStatement
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeriesStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionPolarizedCMObjectExtendsAlgClosedStatement
import Definitions.hex_67.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LiftValuationIntegralNormStatement
import Definitions.hex_fb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValuesStatement
import Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespondStatement
import Definitions.hex_18.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValuesStatement
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLawsStatement
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegraStatement
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionActionInValuesStatement
import Definitions.hex_46.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionIsometryTwistByRootsOfDataIsoStatement
import Definitions.hex_09.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullTorsionIsometryOfTateIsoQStatement
import Definitions.hex_74.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisedRosatiGeneratorValuesMoveAlongIsoStatement
import Definitions.hex_0c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoValuesConstantOfSameCubeThetaStatement
import Definitions.hex_e1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompatStatement
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionLabelsActionCompatStatement
import Definitions.hex_dc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionQuotientActionCompatOfRosatiValuesStatement
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsCoordsRelabelledTwistedDataSeriesStatement
import Definitions.hex_e2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescendedTorsionIsometryThetaCoordinatesStatement
import Definitions.hex_55.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVROverPowerSeriesUniformiserStatement
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModelValuedExtensionStatement
import Definitions.hex_66.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionIsoOfLinearUniformisationTripleStatement
import Definitions.hex_63.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNormPull
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesAlgebraicClosureCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.Relabel

theorem GlobalTheory.Relabel.exists_has : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] [Algebra (PowerSeries O') K] [FaithfulSMul (PowerSeries O') K] [Algebra.IsAlgebraic (PowerSeries O') K], (∀ x, algebraMap (FractionRing O') K (algebraMap O' _ x) = algebraMap (PowerSeries O') K (PowerSeries.C x)) → ∀ (S : Ser a K (algebraMap _ K)) (n : ℕ), n.Prime → Odd n → IsUnit (n : O') → ∀ o₀ : Full D K, o₀.ρ = S.A.ρ → (∀ j, o₀.I.ζ (n ^ j) = S.A.I.ζ (n ^ j) ∧ o₀.Theta (n ^ j) (S.v (n ^ j))) → ∃ o, S.Has o := by sorry
