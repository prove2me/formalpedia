-- Prove2me | Theorems.hex_bc.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_tr_one
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.tr_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:40.386552+00:00
-- url     : https://prove2.me/theorems/bce96728-c2e1-55e7-81d3-af02ba437d0d
-- title:
--   UAxis: tr one
-- statement:
--   The UAxis construction uses the tr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeUnit.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeUnit.lean#L116-L126

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_78.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLineBundleGauge
import Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_a3.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeUnit
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
variable {X Y F Y' Z : Scheme.{0}} {L : LB X} {M : LB Y} {f : F ⟶ X} {g : F ⟶ Y}

theorem GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.tr_one {K : Type} [Fintype K] (hL : L.IsLB) (hM : M.IsLB) {w : LB.Iso (L.pull f) (M.pull g)}
    {φ : K → (Y' ⟶ F)} {φL : K → (Y' ⟶ X)} {φM : K → (Y' ⟶ Y)} {ε : K → ℤ} {c : LB.Gen (LB.LinComb L φL ε)}
    {b : LB.Gen (LB.LinComb M φM ε)} {u : Γ(Y', ⊤)ˣ} (hT : Tr w φ φL φM ε c b u) (r : Z ⟶ Y')
    (hc : ∀ z JL, Good L z JL → val c r z JL = 1) (hb : ∀ z JM, Good M z JM → val b r z JM = 1)
    (hp : ∀ z JL JM, ∏ k, wv w (r ≫ φ k) z JL JM ^ ε k = 1) : r.appTop.hom u.val = 1 := by sorry
