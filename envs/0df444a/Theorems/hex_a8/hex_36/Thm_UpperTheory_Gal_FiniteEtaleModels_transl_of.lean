-- Prove2me | Theorems.hex_a8.hex_36.Thm_UpperTheory_Gal_FiniteEtaleModels_transl_of
-- name    : UpperTheory.Gal.FiniteEtaleModels.transl_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:13:59.687013+00:00
-- url     : https://prove2.me/theorems/a8367dc0-e28b-56af-bb83-f669a0d95e12
-- title:
--   Finite Etale Models: transl of
-- statement:
--   The Finite Etale Models construction uses the transl of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/AdmissibleOfIntegralConjLe.lean#L116-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/AdmissibleOfIntegralConjLe.lean#L116-L138

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_91.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_BaseOnto
import Definitions.hex_ab.hex_29.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_AdmissibleOfIntegralConjLe
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open UpperTheory.Gal.G3 (sp)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.FiniteEtaleModels
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} {L : Link D G} {E : Type} [Field E] [NumberField E] {gb : GBase D.toG E}
  {w : HeightOneSpectrum (𝓞 E)} {q : ℕ} [Fact q.Prime] {r : ℤ} {𝔴 𝔫 : Ideal (𝓞 D.F)} {S : Site gb w q r 𝔴 𝔫}

theorem UpperTheory.Gal.FiniteEtaleModels.transl_of (hSc : Sc D G) (hNum : NumEx) (hCls : ClsEx) (hP : PowCart) (hExt : ExtEx) (hA : StepA) (hB : StepB)
    {k : ℕ} (T : KS L gb k) {N₀ κ : ℕ} {𝔞 𝔞' : Ideal (𝓞 D.F)} (X₁ : Ext S (N₀ * κ) 𝔞') (X₀ : Ext S N₀ 𝔞) (hle : 𝔞' ≤ 𝔞) {M N N₁ : Lv p}
    {c₁ c₀ : ℕ} {a₁ a₀ : 𝓞 D.F} (n₁ : X₁.site.Num M.1 c₁ a₁) (n₀ : X₀.site.Num N.1 c₀ a₀)
    (C₁ : X₁.site.Cl (T.M M).univ c₁ a₁) (C₀ : X₀.site.Cl (T.M N).univ c₀ a₀) {h₁ h₂ : G.GAf} (i₁ : Integ L h₁) (i₂ : Integ L h₂)
    (hκ : ∀ v ∈ LaHat D, ∃ v' ∈ LaHat D, L.actG h₂ v' = κ • v) (hN₁ : ((N₁.1 : ℕ) : 𝓞 D.F) ∈ Ideal.span {(N₀ : 𝓞 D.F)} * 𝔞')
    (ad₂ : ∀ u ∈ L.KN M.1, h₂ * u * h₂⁻¹ ∈ L.KN N₁.1) (ad₁ : ∀ u ∈ L.KN N₁.1, h₁ * u * h₁⁻¹ ∈ L.KN N.1)
    (hcase : h₁ = 1 ∨ ∃ (𝔴' : Ideal (𝓞 D.F)) (i : ℕ), 𝔴'.IsMaximal ∧ uId D q r ≤ 𝔴' ∧ 𝔞' ≤ 𝔞 * 𝔴' ∧ i ≤ D.n ∧
      Ideal.absNorm 𝔴' ^ i ∣ N₁.1 ∧ IsTjElt L q r 𝔴' i h₁) :
    ∃ t, Ok T (h₁ * h₂) (X₁.site.pi T C₁) (X₀.site.pi T C₀) t := by sorry
