-- Prove2me | Theorems.hex_b1.hex_e5.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_sqrt_eq_mul
-- name    : GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.sqrt_eq_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:14.817759+00:00
-- url     : https://prove2.me/theorems/b1e5017a-ba9a-5d06-8840-3b69e9d935d2
-- title:
--   Newform Lift Local Whittaker: sqrt eq mul
-- statement:
--   The Newform Lift Local Whittaker construction uses the sqrt eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L334-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L334-L344

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.sqrt_eq_mul {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (h2 : r ^ 2 = p ^ (k - 1)) :
    Real.sqrt p = p ^ (1 - (k : ℝ) / 2) * r := by sorry
