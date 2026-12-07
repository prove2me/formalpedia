-- Prove2me | Theorems.hex_b3.hex_db.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_locFn_of
-- name    : GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.locFn_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:11.879482+00:00
-- url     : https://prove2.me/theorems/b3dbc59e-d4e4-503b-a166-e44845602c38
-- title:
--   Newform Lift Local Whittaker: loc Fn of
-- statement:
--   The Newform Lift Local Whittaker construction uses the loc Fn of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L230-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L230-L234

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

theorem GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.locFn_of (hB : B0) {φ : G2 → ℂ} {v : Pl} {hh : GL (Fin 2) (Qv v) → G2}
    (hhl : ∀ x, IsLoc2 v x (hh x)) (g₀ : G2) : LocFn v φ g₀ (fun y => φ (g₀ * hh y)) := by sorry
