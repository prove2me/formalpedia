-- Prove2me | Theorems.hex_85.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_eq_one_of_jets
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.eq_one_of_jets
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T15:56:46.718506+00:00
-- url     : https://prove2.me/theorems/85f32081-6cd0-5bb8-ba5f-2fdbc5d5c257
-- title:
--   UAxis: eq one of jets
-- statement:
--   The UAxis construction uses the eq one of jets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeUnit.lean#L228-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeUnit.lean#L228-L245

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_78.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLineBundleGauge
import Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_a3.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeUnit
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)]

theorem GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.eq_one_of_jets (hs : ∀ a : 𝓞 E, star a = H.bar a) {X : Scheme.{0}} (t : SAB H X) {k : Type} [Field k]
    [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : Sp k ⟶ X) {d : ℕ} (g : GermAt t x d)
    (xk : ∀ m, Sp (Jet k (Fin 1 × Fin d) m) ⟶ pullback t.G.hom x) (hx : ∀ m, xk m = (fibPt t x (g.x m)).left)
    (f : Γ(pullback t.G.hom x, ⊤)) (h : ∀ m, (xk m).appTop.hom f = 1) : f = 1 := by sorry
