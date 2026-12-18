-- Prove2me | Theorems.hex_a4.hex_18.Thm_PositivityTheory_Xgn_TeichmullerTest_der_act
-- name    : PositivityTheory.Xgn.TeichmullerTest.der_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:03:28.709414+00:00
-- url     : https://prove2.me/theorems/a41822e7-cff7-5858-a0b4-b849c0330111
-- title:
--   Teichmuller Test: der act
-- statement:
--   The Teichmuller Test construction uses the der act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TeichmullerTestFunction.lean#L511-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TeichmullerTestFunction.lean#L511-L533

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_eb.hex_4b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAtOneCompOfIsDiffOf
import Definitions.hex_a0.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FunctionFamilyIdempotent
import Definitions.hex_92.hex_cb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FunctionFamilyChartFacts
import Definitions.hex_f3.hex_d7.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestCharacterExists
import Definitions.hex_75.hex_75.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TeichmullerTestFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TeichmullerTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  {F : Type} [Field F] {𝔐 : HodgeCpt Y S y} {p : ℕ} {G : GenTors 𝔐 p} {O : Type} [CommRing O] [Algebra O Ω]
  {c' : ∀ k, J k} (P : ChartPack G O c') (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F)
  (sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})) (C : Type) [Field C] [Algebra O C] [Algebra Ω C]
variable {C}
open PositivityTheory.Xgn.FunctionFamilyIdempotent

theorem PositivityTheory.Xgn.TeichmullerTest.der_act [IsNoetherianRing (CR O y c')] [IsIntegrallyClosed (CR O y c')] [IsFractionRing (CR O y c') Ω]
    [Finite (TorsT E (D.p + D.q) p)]
    (θ : Module.Dual (CR O y c') P.L →ₗ[CR O y c'] omega (P.Γ₁.btOrder ⊤))
    (hθ : ∀ (f : augIdeal (P.Γ₁.btOrder ⊤)) w,
      θ w = (augIdeal (P.Γ₁.btOrder ⊤)).toCotangent f ↔ P.Γ₁.IsDerAtOne P.i₁ P.M p f.1.1 w)
    (a : 𝓞 E) (f : augIdeal (P.Γ₁.btOrder ⊤)) (u : Module.Dual (CR O y c') P.L)
    (hu : θ u = (augIdeal (P.Γ₁.btOrder ⊤)).toCotangent f) : ∃ f' : augIdeal (P.Γ₁.btOrder ⊤),
      (∀ t, f'.1.1 t = f.1.1 (mulT _ p a t)) ∧ θ (u ∘ₗ P.ρ a) = (augIdeal (P.Γ₁.btOrder ⊤)).toCotangent f' := by sorry
