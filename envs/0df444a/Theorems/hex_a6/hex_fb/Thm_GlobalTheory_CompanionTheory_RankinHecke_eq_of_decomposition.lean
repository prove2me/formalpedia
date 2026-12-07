-- Prove2me | Theorems.hex_a6.hex_fb.Thm_GlobalTheory_CompanionTheory_RankinHecke_eq_of_decomposition
-- name    : GlobalTheory.CompanionTheory.RankinHecke.eq_of_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:56.192901+00:00
-- url     : https://prove2.me/theorems/a6fb779b-62e2-5faa-98e1-cba047287568
-- title:
--   Rankin Hecke: eq of decomposition
-- statement:
--   The Rankin Hecke construction uses the eq of decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L319-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L319-L326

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

theorem GlobalTheory.CompanionTheory.RankinHecke.eq_of_decomposition (N : ℕ) [NeZero N] {φ T : G2 → ℂ} (lam : ℂ) (hφ : LInv φ) (hT : LInv T)
    (hreal : ∀ x : GL (Fin 2) ℝ, 0 < x.det.val → T (realEmb x) = lam * φ (realEmb x))
    (hc : ∀ u ∈ Gamma0Level N, ∃ c : ℂ, (∀ g, φ (g * finEmb ℚ 2 u) = c * φ g) ∧ ∀ g, T (g * finEmb ℚ 2 u) = c * T g)
    (g : G2) : T g = lam * φ g := by sorry
