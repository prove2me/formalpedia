-- Prove2me | Theorems.hex_4f.hex_f6.Thm_GlobalTheory_CompanionTheory_RankinHecke_sum_eq_sum_wPositions
-- name    : GlobalTheory.CompanionTheory.RankinHecke.sum_eq_sum_wPositions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:01.032654+00:00
-- url     : https://prove2.me/theorems/4ff6713b-2968-528a-b159-c521052b337f
-- title:
--   Rankin Hecke: sum eq sum w Positions
-- statement:
--   The Rankin Hecke construction uses the sum eq sum w Positions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L303-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L303-L309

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

theorem GlobalTheory.CompanionTheory.RankinHecke.sum_eq_sum_wPositions {v : Pl} {φ : G2 → ℂ} {g : G2} {W : GL (Fin 2) (Qv v) → ℂ} (hW : LocFn v φ g W) (ϖ : (Qv v)ˣ)
    {x : GL (Fin 2) (Qv v)} {h : G2} (a : IsLoc2 v x h) {t : ℕ → G2} (ht : ∀ b : ℕ, IsLoc2 v (upm ϖ b) (t b))
    (hinj : Set.InjOn (fun b : ℕ => (b : Qv v)) (Finset.range (pOf v) : Set ℕ)) :
    ∑ b ∈ (Finset.range (pOf v)).image (fun b : ℕ => (b : Qv v)), W (x * upm ϖ b) =
      ∑ b ∈ Finset.range (pOf v), φ (g * h * t b) := by sorry
