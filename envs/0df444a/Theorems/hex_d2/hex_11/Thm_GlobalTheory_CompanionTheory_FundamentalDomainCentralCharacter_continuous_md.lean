-- Prove2me | Theorems.hex_d2.hex_11.Thm_GlobalTheory_CompanionTheory_FundamentalDomainCentralCharacter_continuous_md
-- name    : GlobalTheory.CompanionTheory.FundamentalDomainCentralCharacter.continuous_md
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:07.466582+00:00
-- url     : https://prove2.me/theorems/d2114be4-dbbd-5177-9ca2-c5cfd2219c47
-- title:
--   Fundamental Domain Central Character: continuous md
-- statement:
--   The Fundamental Domain Central Character construction uses the continuous md property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralCharacterIntegralProperties.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralCharacterIntegralProperties.lean#L26-L26

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_e1.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterIntegralProperties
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FundamentalDomainCentralCharacter
open Ad3.R Ad3

theorem GlobalTheory.CompanionTheory.FundamentalDomainCentralCharacter.continuous_md : Continuous md := by sorry
