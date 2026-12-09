-- Prove2me | Theorems.hex_d1.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_WeilMaj_compAt_mul__a69ec5d590a8
-- name    : P2M_GlobalTheory_CompanionTheory_WeilMaj_compAt_mul__a69ec5d590a8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:40:11.511851+00:00
-- url     : https://prove2.me/theorems/d1d8207f-f625-5ea2-ac91-a7c3b6ec1970
-- title:
--   P2 M Global Theory Companion Theory Weil Maj comp At mul  a69ec5d590a8: P2 M Global Theory Companion Theory Weil Maj comp At mul  a69ec5d590a8
-- statement:
--   The P2 M Global Theory Companion Theory Weil Maj comp At mul  a69ec5d590a8 construction uses the P2 M Global Theory Companion Theory Weil Maj comp At mul  a69ec5d590a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSeriesSiegelBound.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSeriesSiegelBound.lean#L63-L65

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeilStatement
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_80.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatDoubledPairSchrodingerFunction
import Definitions.hex_75.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesSiegelBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilMaj
variable {D : D7}

theorem P2M_GlobalTheory_CompanionTheory_WeilMaj_compAt_mul__a69ec5d590a8 (θ : InfFam D) (τ : D.what₂.Tau) {k m n : ℕ} (x : Mx D k m) (y : Mx D m n) :
    compAt θ τ (HMul.hMul x y : Mx D k n) = HMul.hMul (compAt θ τ x) (compAt θ τ y) := by sorry

alias «GlobalTheory».«CompanionTheory».«WeilMaj».«compAt_mul'» := P2M_GlobalTheory_CompanionTheory_WeilMaj_compAt_mul__a69ec5d590a8
