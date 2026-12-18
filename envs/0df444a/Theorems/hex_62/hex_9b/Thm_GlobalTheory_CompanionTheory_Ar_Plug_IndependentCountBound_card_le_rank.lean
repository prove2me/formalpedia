-- Prove2me | Theorems.hex_62.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_Plug_IndependentCountBound_card_le_rank
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.IndependentCountBound.card_le_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:33:11.706438+00:00
-- url     : https://prove2.me/theorems/629b2060-0ace-5e70-8444-310110b4bcb3
-- title:
--   Independent Count Bound: card le rank
-- statement:
--   The Independent Count Bound construction uses the card le rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightCount.lean#L147-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightCount.lean#L147-L206

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e9.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerOriginComponentBoundStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_bc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionHeightBoundStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFrameComponentBoundStatement
import Definitions.hex_24.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelSmallSectionsMulStatement
import Definitions.hex_e4.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompLawsTowerBoundStatement
import Definitions.hex_b5.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormTowerBoundStatement
import Definitions.hex_cc.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeightZeroSectionMembershipStatement
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormHeightCount
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.IndependentCountBound
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
variable {Or : RootOrigin Y S RM Fx} {Fr : Small.GenFrame Or} {h : GenFrEx Xo c} {Z : Comp Xo c}

theorem GlobalTheory.CompanionTheory.Ar.Plug.IndependentCountBound.card_le_rank (G : Top.Given) {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {h : GenFrEx Xo c}
    {e : Comp Xo c → Rul Xo c} (hL : CompLaws U h e) {x : ℝ}
    (hx : ∀ σ, GoodEmb c σ → ∀ k (τ : E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = x)
    {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} [DecidableEq (CMType H)]
    {T : Top.RootTower (CMType H) (Dw.p + Dw.q)} (o : Top.GoodOrigin Y T) {B : ℕ} {b : T.Comp}
    {Fr : Small.GenFrame (o.toTowerOrigin.Or B b)} {Z : Comp Xo c} (Rd : Reading Fr h Z) (hGeo : GeoRead Rd)
    (hp : 1 ≤ Dw.p) (hq : 1 ≤ Dw.q) {u : GlobalTheory.AllWt.Weight Dw} (hu : ∀ τ, StrictAnti (u τ))
    {k₀ τ : ℕ} (hτ : 0 < τ + k₀) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {f : Fin (o.toTowerOrigin.Or B b).Fl.deg → (T.M B b).Ω}
    (hf : ∀ i, f i ∈ modelSmall (o.toTowerOrigin.Or B b) (k₀ • u) R₀)
    (hinj : ∀ (v : GlobalTheory.AllWt.Weight Dw) (s : (T.M B b).Ω), (∀ i, trOf Rd v (s * f i) = 0) → s = 0)
    {n : ℕ} {f' : Fin n → (T.M B b).Ω} (hli : LinearIndependent ℤ f')
    (hsm : ∀ i, ∃ R, f' i ∈ modelSmall (o.toTowerOrigin.Or B b) (τ • u) R) :
    (n : ℕ∞) ≤ ((T.M B b).δ : ℕ∞) *
      Cardinal.toENat (Module.rank c.F (GlobalTheory.AllWt.cuspOn U Z ((τ + k₀) • GlobalTheory.AllWt.wtOf Dw u 0))) := by sorry
