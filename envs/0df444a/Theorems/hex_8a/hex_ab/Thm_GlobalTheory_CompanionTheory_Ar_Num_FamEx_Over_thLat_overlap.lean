-- Prove2me | Theorems.hex_8a.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_thLat_overlap
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.thLat_overlap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:15:35.944423+00:00
-- url     : https://prove2.me/theorems/8aab0d7d-9ec9-5160-9e3d-315d917bd21a
-- title:
--   Over: th Lat overlap
-- statement:
--   The Over construction uses the th Lat overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeTotal.lean#L679-L742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeTotal.lean#L679-L742

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_d3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderFlatBaseChangeStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Definitions.hex_a8.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChange
import Definitions.hex_84.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPointsStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_5f.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpanStatement
import Definitions.hex_82.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSubgroupBaseChangeStatement
import Definitions.hex_c6.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorsionInjectiveStatement
import Definitions.hex_81.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralPointsEqOfGenericStatement
import Definitions.hex_a7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeRelayStatement
import Definitions.hex_99.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionNoetherianChartStatement
import Definitions.hex_5e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeTotal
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  {𝔐 : HodgeCpt Y S y} {p : ℕ} {G : GenTors 𝔐 p} {O : Type} [CommRing O] [Algebra O Ω] {s t : ∀ k, J k} {F : Type}
  [Field F]

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.thLat_overlap (hp : p.Prime) (hpS : p ∈ S) (hs : mseg y s ≠ 0) (ht : mseg y t ≠ 0) [CharZero Ω]
    [Finite (TorsT E (D.p + D.q) p)] [IsNoetherianRing (CR O y s)] [IsIntegrallyClosed (CR O y s)]
    [IsFractionRing (CR O y s) Ω] [IsNoetherianRing (CR O y t)] [IsIntegrallyClosed (CR O y t)]
    [IsFractionRing (CR O y t) Ω] (P₁ : ChartPack G O s) (P₂ : ChartPack G O t)
    (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F) (sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}))
    (hsurj : Function.Surjective pq) (hsec : IsSec pq sc) {r : ℕ} (v : Fin r → 𝔐.Li)
    {z : ((Fin (D.p + D.q) → F) → Ω) × (Fin r → Ω)} (hz : z ∈ thLat P₁ pq sc v) :
    ∃ m : ℕ, (mseg y s / mseg y t) ^ m • z ∈ thLat P₂ pq sc v := by sorry
