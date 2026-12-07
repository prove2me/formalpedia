-- Prove2me | Theorems.hex_68.hex_3a.Thm_GlobalTheory_CompanionTheory_RankinHecke_move_past
-- name    : GlobalTheory.CompanionTheory.RankinHecke.move_past
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:06.538281+00:00
-- url     : https://prove2.me/theorems/683a3243-c093-5af4-adbf-fc0026542a12
-- title:
--   Rankin Hecke: move past
-- statement:
--   The Rankin Hecke construction uses the move past property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L267-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L267-L284

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinHecke.move_past (hB0 : B0) {v : Pl} {φ : G2 → ℂ} {y h : G2} {c₀ c₁ : ℂ} (hc₁ : c₁ ≠ 0) {x₀ : GL (Fin 2) (Qv v)}
    (hl : IsLoc2 v x₀ h) (hfa : finAt v y = x₀) (h0 : ∀ g, φ (g * y) = c₀ * φ g) (h1 : ∀ g, φ (g * h) = c₁ * φ g)
    {x : GL (Fin 2) (Qv v)} {t : G2} (ht : IsLoc2 v x t) (g : G2) : φ (g * y * t) = c₀ * c₁⁻¹ * φ (g * h * t) := by sorry
