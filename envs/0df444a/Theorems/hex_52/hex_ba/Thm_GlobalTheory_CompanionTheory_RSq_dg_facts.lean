-- Prove2me | Theorems.hex_52.hex_ba.Thm_GlobalTheory_CompanionTheory_RSq_dg_facts
-- name    : GlobalTheory.CompanionTheory.RSq.dg_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:07:57.93851+00:00
-- url     : https://prove2.me/theorems/52ba6754-6c89-5dfe-875b-6e7031e00d35
-- title:
--   RSq: dg facts
-- statement:
--   The RSq construction uses the dg facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L357-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L357-L369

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

theorem GlobalTheory.CompanionTheory.RSq.dg_facts {p : ℕ} {P : ℚˣ} (hP : (P : ℚ) = p) :
    ((toReal (dg2 1 P))⁻¹ : GL (Fin 2) ℝ).det.val = (p : ℝ)⁻¹ ∧
    (((toReal (dg2 1 P))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
    (((toReal (dg2 1 P))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (p : ℝ)⁻¹ ∧
    (((toReal (dg2 1 P))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
    (((toReal (dg2 1 P))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by sorry
