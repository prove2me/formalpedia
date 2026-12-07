-- Prove2me | Theorems.hex_97.hex_a5.Thm_GlobalTheory_CompanionTheory_RankinHecke_hecke_std
-- name    : GlobalTheory.CompanionTheory.RankinHecke.hecke_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:57.993341+00:00
-- url     : https://prove2.me/theorems/97a567ef-0fe3-569e-9496-b0dae3756563
-- title:
--   Rankin Hecke: hecke std
-- statement:
--   The Rankin Hecke construction uses the hecke std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L346-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L346-L391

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

theorem GlobalTheory.CompanionTheory.RankinHecke.hecke_std (hB0 : B0) (hC0 : C0) (hC1 : C1) (N : ℕ) [NeZero N] (ω : HeckeCharacter ℚ) (φ : G2 → ℂ) (lam : ℂ) (v : Pl)
    (hleft : LInv φ)
    (hgood : ∀ v, ¬ pOf v ∣ N → ∀ x ∈ integralGL (Qv v) 2, ∀ h, IsLoc2 v x h → ∀ g, φ (g * h) = φ g)
    (hbad : ∀ v, pOf v ∣ N → ∀ x d, GammaZeroLevelMembership (N.factorization (pOf v)) x d → ∀ h, IsLoc2 v x h → ∀ g,
      φ (g * h) = (localChar ω v d : ℂ) * φ g)
    (hglob : ∀ κ : KA, (∀ w, infAt w κ.1 = 1) → (∀ v, pOf v ∣ N → finAt v κ.1 = 1) → ∀ g, φ (g * κ.1) = φ g)
    (hcond : pOf v ∣ N → quasiCharConductor (localChar ω v) = N.factorization (pOf v))
    (ϖ : (Qv v)ˣ) (hϖ : (ϖ : Qv v) = (pOf v : ℕ)) (t : ℕ → G2) (t' : G2)
    (ht : ∀ b : ℕ, IsLoc2 v (upm ϖ b) (t b)) (ht' : IsLoc2 v (dg2 1 ϖ) t')
    (hreal : ∀ x : GL (Fin 2) ℝ, 0 < x.det.val →
      ∑ b ∈ Finset.range (pOf v), φ (realEmb x * t b) + (if pOf v ∣ N then 0 else φ (realEmb x * t')) = lam * φ (realEmb x))
    (g : G2) :
    ∑ b ∈ Finset.range (pOf v), φ (g * t b) + (if pOf v ∣ N then 0 else φ (g * t')) = lam * φ g := by sorry
