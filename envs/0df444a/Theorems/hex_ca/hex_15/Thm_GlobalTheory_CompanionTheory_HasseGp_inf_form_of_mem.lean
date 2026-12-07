-- Prove2me | Theorems.hex_ca.hex_15.Thm_GlobalTheory_CompanionTheory_HasseGp_inf_form_of_mem
-- name    : GlobalTheory.CompanionTheory.HasseGp.inf_form_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:19.569525+00:00
-- url     : https://prove2.me/theorems/ca1528ff-15fe-53b9-a878-7a24d5a0361e
-- title:
--   Hasse Gp: inf form of mem
-- statement:
--   The Hasse Gp construction uses the inf form of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasseNormGroupProperty.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasseNormGroupProperty.lean#L64-L69

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisOfIsQuadraticExtension
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasseNormGroupProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HasseGp
open GlobalTheory.QuadSymbol Matrix
open GroundTheory.Automorphic.Reduction (finEval infEval)
open GroundTheory.Global.AdicLiesOver
open AdeleBaseChange SemiLocal
variable {K : Type} [Field K] [NumberField K]
variable (e : Module.Basis (Fin 2) ℚ K) (h0 : e 0 = 1) {δ : ℚ} (h1 : e 1 * e 1 = algebraMap ℚ K δ)
include h0 h1

theorem GlobalTheory.CompanionTheory.HasseGp.inf_form_of_mem (v : InfinitePlace ℚ) (x : (v.Completion)ˣ)
    (h : x ∈ (IdeleNorm.infiniteLocalNorm K v).range) :
    ∃ a b : v.Completion, (x : v.Completion) = a ^ 2 - algebraMap ℚ v.Completion δ * b ^ 2 := by sorry
