-- Prove2me | Theorems.hex_60.hex_4f.Thm_GlobalTheory_AbelianLetters_re_hermForm_eq
-- name    : GlobalTheory.AbelianLetters.re_hermForm_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:46:28.73411+00:00
-- url     : https://prove2.me/theorems/604fd5f4-0f30-5563-aaa0-d51f6c2dd4f1
-- title:
--   Abelian Letters: re herm Form eq
-- statement:
--   The Abelian Letters construction uses the re herm Form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSubspaceIsometric.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSubspaceIsometric.lean#L49-L71

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcModelWitnessExtensionStatement
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsBigOPowIffIteratedFDerivEqZero
import Definitions.hex_65.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertTrivialOfNowhereVanishing
import Definitions.hex_9d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCharacterRatioExpMulStatement
import Definitions.hex_9e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioDifferentiableAtOriginStatement
import Definitions.hex_2c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorPowScaleInvEqStatement
import Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivTorusCoordinateRatioEqZeroOfTangentStatement
import Definitions.hex_54.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioEqTorusCoordOverOriginStatement
import Definitions.hex_1c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLinearLiftAdditiveHolomorphicAbelianStatement
import Definitions.hex_52.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEntireUnitAppellHumbertFrameRatioStatement
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FactorCommutatorEqOfNonvanishingStatement
import Definitions.hex_94.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaCharOffNeZeroDifferentiableQuasiPeriodicStatement
import Definitions.hex_4e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemRealSpanPeriodsOfCharacterKernelStatement
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
open GlobalTheory GlobalTheory.AbelianLetters
open AppellHumbertTrivial

theorem GlobalTheory.AbelianLetters.re_hermForm_eq {g g' : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (Hm' : Matrix (Fin g') (Fin g') ℂ)
    (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (s : Set (Fin g → ℂ))
    (hs : ∀ p ∈ s, ∀ q ∈ s, (hermForm Hm' (F p) (F q)).im = (hermForm Hm p q).im) (z : Fin g → ℂ)
    (hz : z ∈ Submodule.span ℝ s) (hi : Complex.I • z ∈ Submodule.span ℝ s) :
    (hermForm Hm' (F z) (F z)).re = (hermForm Hm z z).re := by sorry
