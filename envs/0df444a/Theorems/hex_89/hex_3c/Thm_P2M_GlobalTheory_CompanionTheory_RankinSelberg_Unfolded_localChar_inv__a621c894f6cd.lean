-- Prove2me | Theorems.hex_89.hex_3c.Thm_P2M_GlobalTheory_CompanionTheory_RankinSelberg_Unfolded_localChar_inv__a621c894f6cd
-- name    : P2M_GlobalTheory_CompanionTheory_RankinSelberg_Unfolded_localChar_inv__a621c894f6cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:16.096991+00:00
-- url     : https://prove2.me/theorems/893cb277-f7e7-5412-ae86-c7b5a16c0a0c
-- title:
--   P2 M Global Theory Companion Theory Rankin Selberg Unfolded local Char inv  a621c894f6cd: P2 M Global Theory Companion Theory Rankin Selberg Unfolded local Char inv  a621c894f6cd
-- statement:
--   The P2 M Global Theory Companion Theory Rankin Selberg Unfolded local Char inv  a621c894f6cd construction uses the P2 M Global Theory Companion Theory Rankin Selberg Unfolded local Char inv  a621c894f6cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L18-L21

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b8.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProduct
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
open Ad3 Ad3.R

theorem P2M_GlobalTheory_CompanionTheory_RankinSelberg_Unfolded_localChar_inv__a621c894f6cd (c : HeckeCharacter ℚ) (v : Pl) :
    localChar c⁻¹ v = (localChar c v)⁻¹ := by sorry

alias «GlobalTheory».«CompanionTheory».«RankinSelberg».«Unfolded».«localChar_inv'» := P2M_GlobalTheory_CompanionTheory_RankinSelberg_Unfolded_localChar_inv__a621c894f6cd
