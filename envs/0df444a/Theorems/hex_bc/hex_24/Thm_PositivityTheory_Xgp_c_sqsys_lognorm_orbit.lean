-- Prove2me | Theorems.hex_bc.hex_24.Thm_PositivityTheory_Xgp_c_sqsys_lognorm_orbit
-- name    : PositivityTheory.Xgp.c_sqsys.lognorm_orbit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T03:55:32.362757+00:00
-- url     : https://prove2.me/theorems/bc24d77b-50eb-555a-b2e3-139446ea9350
-- title:
--   c sqsys: lognorm orbit
-- statement:
--   The c sqsys construction uses the lognorm orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LognormOrbit.lean#L115-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LognormOrbit.lean#L115-L168

import Mathlib
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem PositivityTheory.Xgp.c_sqsys.lognorm_orbit {τ : Ψ} {a : Fin N} {k₀ : K} {g h : MRing fun o : Option K => ι (o.getD k₀)}
    {dg dh : Option K → ℕ} (hg : IsMultiHomog g dg) (hh : IsMultiHomog h dh) {A : Ψ × Fin N → HermLine ι}
    (hxi : ∑ p, xiCoef τ a p * (A p).a k₀ = -2)
    (hdeg : ∀ o : Option K, (dg o : ℤ) - dh o =
      o.elim 1 fun k => -(∑ p, xiCoef τ a p * (A p).a k) - if k₀ = k then 1 else 0)
    {z z' : (Σ o : Option K, ι (o.getD k₀)) → ℂ} (ho : SameOrbit z' z)
    (h₀ : ∀ k, ∃ i, fstPt k₀ z ⟨k, i⟩ ≠ 0) (h₁ : ∀ k, ∃ i, sndPt k₀ z ⟨k, i⟩ ≠ 0)
    (g0 : eval z (map (Int.castRingHom ℂ) g) ≠ 0) (h0 : eval z (map (Int.castRingHom ℂ) h) ≠ 0) :
    eval z' (map (Int.castRingHom ℂ) g) ≠ 0 ∧ eval z' (map (Int.castRingHom ℂ) h) ≠ 0 ∧
      lognorm τ a k₀ g h A z' = lognorm τ a k₀ g h A z := by sorry
