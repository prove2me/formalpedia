-- Prove2me | Theorems.hex_59.hex_60.Thm_GlobalTheory_CompanionTheory_RankinSelbergHeckeProjection_eig_relation
-- name    : GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.eig_relation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:24.633336+00:00
-- url     : https://prove2.me/theorems/5960381c-abab-5824-8e2d-f0b83d9c7353
-- title:
--   Rankin Selberg Hecke Projection: eig relation
-- statement:
--   The Rankin Selberg Hecke Projection construction uses the eig relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L311-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L311-L391

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform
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
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
open GroundTheory.Automorphic.Reduction

theorem GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.eig_relation {φ : G2 → ℂ} {ω c : HeckeCharacter ℚ} {μ : Measure G2} {𝓕 : Set G2} {C : ℝ}
    (hc : Continuous φ) (hb : ∀ g, ‖φ g‖ ≤ C) (hl : LInv φ)
    (hcen : ∀ (z : Jd) g, φ (dg2 z z * g) = (ω.toIdele z : ℂ) * φ g) (hc2 : c * c = 1)
    (hG : ∀ F : G2 → ℂ, Continuous F → (∃ C, ∀ g, ‖F g‖ ≤ C) → LInv F → CInv F →
      ∀ h, ∫ g in 𝓕 ∩ band, F (g * h) ∂μ = ∫ g in 𝓕 ∩ band, F g ∂μ)
    (hs : μ (𝓕 ∩ band) < ∞) {v : Pl} (hloc : ∀ x, ∃ h, IsLoc2 v x h)
    (hext : ∀ g g' : G2, (∀ v, finAt v g = finAt v g') → (∀ w, infAt w g = infAt w g') → g = g')
    (hlast : ∀ (x : Qv v) (a d : (Qv v)ˣ), ∃ (x' : 𝔸[ℚ]) (a' d' : Jd), IsLoc2 v (uni2 x) (uni2 x') ∧
      IsLoc2 v (dg2 a d) (dg2 a' d') ∧ adelicChar ℚ x' = localAdelicChar ℚ v x ∧ (a = d → a' = d') ∧
      ∀ c : HeckeCharacter ℚ, (c.toIdele a' : ℂ) = localChar c v a ∧ (c.toIdele d' : ℂ) = localChar c v d)
    (hcu : IsUnramifiedChar (localChar c v)) {lam : ℂ} (hT : ∀ g W, LocFn v φ g W → TypeT lam W)
    {ϖ : (Qv v)ˣ} {B : Finset (Qv v)} (hR : Reps ϖ B) {h : G2} (hv : finAt v h = 1)
    (h0 : Pr μ 𝓕 φ c 1 h ≠ 0) :
    lam = ((localChar c v ϖ⁻¹ : ℂˣ) : ℂ) * ((localChar ω v ϖ : ℂˣ) : ℂ) * conj lam := by sorry
