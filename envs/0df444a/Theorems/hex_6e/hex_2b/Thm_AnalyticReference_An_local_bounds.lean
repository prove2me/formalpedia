-- Prove2me | Theorems.hex_6e.hex_2b.Thm_AnalyticReference_An_local_bounds
-- name    : AnalyticReference.An.local_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:24:10.573141+00:00
-- url     : https://prove2.me/theorems/6e2b0966-db71-5bbc-a301-66bd71532d66
-- title:
--   An: local bounds
-- statement:
--   The An construction uses the local bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ReferenceGeometryHolomorphicInverse.lean#L72-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ReferenceGeometryHolomorphicInverse.lean#L72-L146

import Definitions.hex_7a.hex_f3.Def_Development_WeilBound_CoreStatements_CentralCharts_IsCoeffAtOfSmul
import Definitions.hex_8d.hex_c9.Def_Development_WeilBound_CoreStatements_CentralCharts_ChartAnalytic
import Definitions.hex_38.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_OneLeDimFl
import Definitions.hex_92.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdegStatement
import Definitions.hex_08.hex_74.Def_Development_WeilBound_CoreStatements_CentralCharts_ReferenceGeometryHolomorphicInverse
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {Xo : ∀ l : Tor.Level H, Moduli D l} {l : Tor.Level H} {c : Coeff l} [NumberField c.F]
  {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω] [CharZero Ω]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem AnalyticReference.An.local_bounds (hG : Top.Given) (h0 : Flat.FlatLineGenerator) (h1 : Flat.FlatLineGeneratorComponent) (hGl : Top.IsGlobal Xo l c Y)
    (hS : SplitComps Y) (hpq : 1 ≤ D.p + D.q)
    (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag) {n : ℕ} {Bd : Set ((Σ k, J k) → ℂ)}
    (hBd : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) w, CoordsAt 𝔐.ξ y z w → (w ∈ Bd ↔ ¬ 𝔐.Interior z))
    (χ : SncChart (mCoordIdeal y) n Bd) (xdeg : CMType H × Fin (D.p + D.q) → K → ℤ)
    (e : CMType H × Fin (D.p + D.q) → Ω) (hx : CMType H × Fin (D.p + D.q) → HermLine J) (hroot : Fl.RootLines xdeg e)
    (hhod : ∀ r, Fl.IsHodgeLine r (e r) (hx r)) (hdg : ∀ r, (hx r).a = xdeg r) (τ : CMType H) (i : Fin (D.p + D.q)) :
    Tame χ.a (fun t => -∑ k ∈ Finset.Iic i, Real.log ((hx (τ, k)).h (χ.γ t))) ∧
      (χ.a = 0 → PshAt0 (fun t => -∑ k ∈ Finset.Iic i, Real.log ((hx (τ, k)).h (χ.γ t))) ∧
        ((i : ℕ) + 1 = D.p + D.q → PshAt0 fun t => ∑ k ∈ Finset.Iic i, Real.log ((hx (τ, k)).h (χ.γ t)))) := by sorry
