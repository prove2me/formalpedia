-- Prove2me | Theorems.hex_6f.hex_f7.Thm_GlobalTheory_CompanionTheory_RSLift_coeff_zero
-- name    : GlobalTheory.CompanionTheory.RSLift.coeff_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:56.522845+00:00
-- url     : https://prove2.me/theorems/6ff78752-869f-56da-9027-2cba495ebb82
-- title:
--   RSLift: coeff zero
-- statement:
--   The RSLift construction uses the coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L507-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L507-L534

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
variable {k : ℕ} {χ : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) (k : ℤ)} {a : ℕ → ℂ}

theorem GlobalTheory.CompanionTheory.RSLift.coeff_zero {b : ℕ → ℂ} {r : ℝ} (hr : 0 < r) (hb : Summable fun n => b n * (r : ℂ) ^ n)
    (q : ℕ → ℂ) (hq0 : ∀ m, q m ≠ 0) (hq : Tendsto q atTop (𝓝 0))
    (hs : ∀ m, HasSum (fun n => b n * q m ^ n) 0) (n : ℕ) : b n = 0 := by sorry
