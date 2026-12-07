-- Prove2me | Theorems.hex_be.hex_47.Thm_GlobalTheory_CompanionTheory_RSLift_res_add_mul
-- name    : GlobalTheory.CompanionTheory.RSLift.res_add_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:14.003359+00:00
-- url     : https://prove2.me/theorems/be472303-6430-557e-8d00-0b086ce88997
-- title:
--   RSLift: res add mul
-- statement:
--   The RSLift construction uses the res add mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L74-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L74-L88

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
variable {N}

theorem GlobalTheory.CompanionTheory.RSLift.res_add_mul {a b c d : 𝔸f} (ha : a ∈ levelIdeal N) (hb : b ∈ integralFiniteAdeles (𝓞 ℚ) ℚ)
    (hc : c ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) (hd : d ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) :
    res N (a * b + c * d) = res N c * res N d := by sorry
