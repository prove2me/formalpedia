-- Prove2me | Theorems.hex_4d.hex_4e.Thm_GlobalTheory_CompanionTheory_RSLift_scalar_diagonal_archimedean_finite_split
-- name    : GlobalTheory.CompanionTheory.RSLift.scalar_diagonal_archimedean_finite_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:09.020428+00:00
-- url     : https://prove2.me/theorems/4d4e4e15-84d4-53c0-a5e5-7672e2b5094c
-- title:
--   RSLift: scalar diagonal archimedean finite split
-- statement:
--   The RSLift construction uses the scalar diagonal archimedean finite split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L438-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L438-L448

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

theorem GlobalTheory.CompanionTheory.RSLift.scalar_diagonal_archimedean_finite_split (p : Jd) (ht : (RationalIdeles.realPart p : ℝ) ≠ 0) :
    dg2 p p = realEmb (kGL (((RationalIdeles.realPart p : ℝˣ) : ℝ) : ℂ) (by exact_mod_cast ht)) *
      finEmb ℚ 2 (dg2 (IdeleGroup.toFinite ℚ p) (IdeleGroup.toFinite ℚ p)) := by sorry
