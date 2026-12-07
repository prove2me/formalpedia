-- Prove2me | Theorems.hex_65.hex_65.Thm_GlobalTheory_CompanionTheory_RSq_archLift_tri
-- name    : GlobalTheory.CompanionTheory.RSq.archLift_tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:07:51.571843+00:00
-- url     : https://prove2.me/theorems/65654fc8-32a9-5b28-9846-de9b02416074
-- title:
--   RSq: arch Lift tri
-- statement:
--   The RSq construction uses the arch Lift tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L332-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L332-L340

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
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
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift toReal)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical UpperHalfPlane

theorem GlobalTheory.CompanionTheory.RSq.archLift_tri (k : ℕ) (f : ℍ → ℂ) {g x : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (hx : 0 < x.det.val)
    (h10 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) :
    archLift (k : ℤ) f (g * x) = (Real.sqrt g.det.val : ℂ) ^ (k : ℤ) * (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) ^ (-(k : ℤ)) *
      ((Real.sqrt x.det.val : ℂ) ^ (k : ℤ) * denom x (UpperHalfPlane.I : ℂ) ^ (-(k : ℤ))) * f (g • x • UpperHalfPlane.I) := by sorry
