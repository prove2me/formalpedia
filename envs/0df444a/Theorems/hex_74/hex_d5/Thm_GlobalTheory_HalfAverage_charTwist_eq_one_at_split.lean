-- Prove2me | Theorems.hex_74.hex_d5.Thm_GlobalTheory_HalfAverage_charTwist_eq_one_at_split
-- name    : GlobalTheory.HalfAverage.charTwist_eq_one_at_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:22:28.259539+00:00
-- url     : https://prove2.me/theorems/74d59197-1427-5b3b-ac3e-42036751f9dd
-- title:
--   Half Average: char Twist eq one at split
-- statement:
--   The Half Average construction uses the char Twist eq one at split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictionWeilDataTwistCharacterTrivialSplitPla.lean#L60-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictionWeilDataTwistCharacterTrivialSplitPla.lean#L60-L226

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
import Definitions.hex_bd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLeftInverseIsotropicFrameKillingEmbeddingStatement
import Definitions.hex_a1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfAdelicHomDecomposeIsotropicMiddleComplementStatement
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionComplementTranslatesLocallyConstStatement
import Definitions.hex_87.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHalfInvariantFormIsotropicAverageNeZeroStatement
import Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPosIntegralHalfAdelicMatrixLeftMulEqStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_28.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionWeilDataTwistCharacterTrivialSplitPla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfAverage
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
variable {D : D7}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

theorem GlobalTheory.HalfAverage.charTwist_eq_one_at_split : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.IsIsoSplit V V' C B → ∀ (ψ : AddChar (AF D.host.F) ℂ) (χS χT χT' : (AE D)ˣ →* Circle) (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (ω' : GA D V' × GA D W →* Module.End ℂ (WO V' W → ℂ)), IsWeilDatumO ψ V W χS χT ω → IsWeilDatumO ψ V' W χS χT' ω' → ∀ (μ : Measure (Mx D W.rank r)) (𝓨 : Set (Mx D W.rank r)), IsCovolOne (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.ratMx D W.rank r) μ 𝓨 → ∀ c : GA D W →* Circle, (∀ h f, IsThetaFunO ψ V W f → GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 (ω (1, h) f) = (c h : ℂ) • ω' (1, h) (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 f)) → ∀ e, IsSplitIdem D e → ∀ g, Formalism.L2.Theta.SuppAt e W g → c g = 1 := by sorry
