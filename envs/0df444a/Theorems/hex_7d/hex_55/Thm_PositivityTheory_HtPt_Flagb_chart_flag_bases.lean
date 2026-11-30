-- Prove2me | Theorems.hex_7d.hex_55.Thm_PositivityTheory_HtPt_Flagb_chart_flag_bases
-- name    : PositivityTheory.HtPt.Flagb.chart_flag_bases
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:10.053844+00:00
-- url     : https://prove2.me/theorems/7d55be77-f53d-5a60-85e1-9e86a2f9e3c9
-- title:
--   Flagb: chart flag bases
-- statement:
--   The Flagb construction uses the chart flag bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ChartMonNeZero.lean#L342-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ChartMonNeZero.lean#L342-L398

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
import Definitions.hex_f7.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbGeo
import Definitions.hex_4e.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChartMonNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles

theorem PositivityTheory.HtPt.Flagb.chart_flag_bases : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)) (Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)) (Fl : 𝔐.Flag) (xdeg : CMType H × Fin (D.p + D.q) → K → ℤ) (e : CMType H × Fin (D.p + D.q) → Ω) (τ : CMType H) (σ : E →+* Ω) (d : Ω), IsHTFamily 𝔐 p o Dc → HTFree 𝔐 p → Fl.RootLines xdeg e → (∀ a : 𝓞 E, σ (a : E) = 𝔐.emb (Sum.inl τ) a) → (∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, ∃ ds : chartRing o (mseg y) s.1, (ds : Ω) = d ∧ GeneratesDiff σ ds) → ∃ (wW : Fin D.p → Module.Dual Ω (Module.Dual Ω 𝔐.Li)) (wM : Fin D.q → Module.Dual Ω 𝔐.Li), ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, ∃ (bW : Module.Basis (Fin D.p) (chartRing o (mseg y) s.1) (Module.Dual (chartRing o (mseg y) s.1) ((Dc s).omHT (σ.comp (cmConj E).toRingHom)))) (bM : Module.Basis (Fin D.q) (chartRing o (mseg y) s.1) ((Dc s).omHT σ)), (∀ a : Fin D.p, ∃ cf : Fin D.p → Ω, (∀ a', a < a' → cf a' = 0) ∧ cf a = chartMon y s.1 (xdeg (τ, Fin.castAdd D.q a)) ∧ ∀ z : (Dc s).omHT (σ.comp (cmConj E).toRingHom), (bW a z).1 = ∑ a', cf a' * wW a' z.1) ∧ ∀ a : Fin D.q, ∃ cf : Fin D.q → Ω, (∀ a', a < a' → cf a' = 0) ∧ cf a = chartMon y s.1 (xdeg (τ, Fin.natAdd D.p a)) ∧ (bM a).1 = ∑ a', cf a' • wM a' := by sorry
