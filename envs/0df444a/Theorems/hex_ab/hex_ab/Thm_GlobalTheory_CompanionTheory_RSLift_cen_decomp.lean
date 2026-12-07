-- Prove2me | Theorems.hex_ab.hex_ab.Thm_GlobalTheory_CompanionTheory_RSLift_cen_decomp
-- name    : GlobalTheory.CompanionTheory.RSLift.cen_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:39.77079+00:00
-- url     : https://prove2.me/theorems/ababc5dd-654e-5950-89e0-1945c3db2ed3
-- title:
--   RSLift: cen decomp
-- statement:
--   The RSLift construction uses the cen decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L454-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L454-L478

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

theorem GlobalTheory.CompanionTheory.RSLift.cen_decomp (z : Jd) : ∃ (a : ℚˣ) (t : ℝ) (ht : (t : ℂ) ≠ 0) (d : 𝔸fˣ), 0 < t ∧ d ∈ IdeleGroup.finiteLevel 0 ∧
    (∀ c : HeckeCharacter ℚ, IsOfFinOrder c → c.toIdele z = c.toIdele (IdeleGroup.ofFinite d)) ∧
    ∀ g : G2, dg2 z z * g = diagonal ℚ 2 (dg2 a a) * g * realEmb (kGL (t : ℂ) ht) * finEmb ℚ 2 (dg2 d d) := by sorry
