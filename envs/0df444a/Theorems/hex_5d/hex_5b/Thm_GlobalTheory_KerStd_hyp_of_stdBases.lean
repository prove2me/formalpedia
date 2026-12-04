-- Prove2me | Theorems.hex_5d.hex_5b.Thm_GlobalTheory_KerStd_hyp_of_stdBases
-- name    : GlobalTheory.KerStd.hyp_of_stdBases
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:48:34.655868+00:00
-- url     : https://prove2.me/theorems/5d5bf380-7209-5df7-90cd-9c73ee3b1edf
-- title:
--   Ker Std: hyp of std Bases
-- statement:
--   The Ker Std construction uses the hyp of std Bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardBasesHyperbolicPairOrthonormal.lean#L27-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardBasesHyperbolicPairOrthonormal.lean#L27-L52

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_3b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusLiftMovesLetterCoordinatesStatement
import Definitions.hex_e4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasisCoordinatesDualStatement
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaTauOrthonormalBasisSumCoordinatesStatement
import Definitions.hex_1a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLocalBasisStandardCoordLeOneInertStatement
import Definitions.hex_5a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIntegralSigmaSqFixedStatement
import Definitions.hex_75.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIsotropicStatement
import Definitions.hex_e3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesDualStatement
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceDualExpansionOrbitLengthStatement
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearFormsHyperbolicCoordinatesEqTargetStatement
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesScaledEqOrthonormalBasisSeriesStatement
import Definitions.hex_ea.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardBasesHyperbolicPairOrthonormal
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory.KerStd.HypCoord

theorem GlobalTheory.KerStd.hyp_of_stdBases : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p), UnrOK (MaximalUnramifiedExtension p) p σ → OrbitPlaces.OrbOK D p → ((IsResidueClassZero D p ∧ hP D p ≠ 0) ∨ IsSg D p) → ∀ (om oms : Fin (nP D p / 2) → MaximalUnramifiedExtension p), OwOK (nP D p) σ om oms → TrDual (nP D p) σ om oms → ∀ (R : Finset (OrbitPlaces.Pl D)), OrbitPlaces.IsReps D p R → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E), admitted D N N' L L' → StdBases D lam L P → StdBases D lam L' P' → ∀ (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), LocBasis D p (YYl D L L') b → TaylorLogMetric.Orthonormal D b → ∃ f f' : (R × Fin (nP D p / 2)) × Fin N × Fin N' → Fin r → MaximalUnramifiedExtension p, HypPair σ f f' ∧ ∀ (c : ℂ_[p]) (G : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]), (MvPowerSeries.subst (fun v : OrbitPlaces.Pl D × Fin N × Fin N' => (MvPowerSeries.C c * MvPowerSeries.X v : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p])) (stdSer D lam (fun _ => 1) P P' G) : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p]) = MvPowerSeries.subst (hypZ D p σ om oms R f f') (thOrth D lam c b G) := by sorry
