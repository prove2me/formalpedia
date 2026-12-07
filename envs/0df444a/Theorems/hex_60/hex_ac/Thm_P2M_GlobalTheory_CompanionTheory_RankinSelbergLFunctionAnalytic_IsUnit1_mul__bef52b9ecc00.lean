-- Prove2me | Theorems.hex_60.hex_ac.Thm_P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_mul__bef52b9ecc00
-- name    : P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_mul__bef52b9ecc00
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:43.110734+00:00
-- url     : https://prove2.me/theorems/60ac7150-70cd-510a-9551-3a3c9c9e5340
-- title:
--   P2 M Global Theory Companion Theory Rankin Selberg LFunction Analytic Is Unit1 mul  bef52b9ecc00: P2 M Global Theory Companion Theory Rankin Selberg LFunction Analytic Is Unit1 mul  bef52b9ecc00
-- statement:
--   The P2 M Global Theory Companion Theory Rankin Selberg LFunction Analytic Is Unit1 mul  bef52b9ecc00 construction uses the P2 M Global Theory Companion Theory Rankin Selberg LFunction Analytic Is Unit1 mul  bef52b9ecc00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L62-L64

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Definitions.hex_cb.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLFunctionAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic

theorem P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_mul__bef52b9ecc00 {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {a b : Fˣ →* ℂˣ} (ha : IsUnit1 a) (hb : IsUnit1 b) : IsUnit1 (a * b) := by sorry

alias «GlobalTheory».«CompanionTheory».«RankinSelbergLFunctionAnalytic».«IsUnit1».«mul'» := P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_mul__bef52b9ecc00
