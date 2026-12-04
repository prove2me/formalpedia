-- Prove2me | Theorems.hex_4e.hex_2d.Thm_RootFieldNumerics_RF_VP_frame_vals
-- name    : RootFieldNumerics.RF.VP.frame_vals
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:43.326491+00:00
-- url     : https://prove2.me/theorems/4e2d65da-350b-57b9-b7e1-4a2a73c0a6b3
-- title:
--   VP: frame vals
-- statement:
--   The VP construction uses the frame vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/MemGenFibre.lean#L244-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/MemGenFibre.lean#L244-L301

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_62.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeExteriorLatticeComparison
import Definitions.hex_bc.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniversalLieModelPullbackStatement
import Definitions.hex_5d.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombTangentIffLinearSumStatement
import Definitions.hex_6d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasisStatement
import Definitions.hex_0c.hex_9a.Def_Development_WeilBound_CoreStatements_FlagImmersions_MemGenFibre
import Theorems.hex_93.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_coeff_of_span
import Theorems.hex_81.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_frame_change
import Theorems.hex_13.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_spec_dual_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d4.hex_31.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_spec_dual_comp__c182db6f57d0
import Theorems.hex_4e.hex_a7.Thm_PositivityTheory_HtPt_Mb_centre
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr (spec_dual_comp spec_dual_comp' frame_change coeff_of_span)
noncomputable section
open RootFieldNumerics RootFieldNumerics.RF
open RootFieldNumerics.RF.VP
variable {L : Type} [Field L]

theorem RootFieldNumerics.RF.VP.frame_vals {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {U : Set (Xo.XF c)}
    {Z : CptOver Y U} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
    {y : (Σ k, J k) → Ω} {𝔐 : HodgeCpt Y S y} {i : Z.Ω →+* Ω} {j : Z.V →+ 𝔐.Li} (ht : CptIn.IsTie Z 𝔐 i j)
    {z : Spec (CommRingCat.of L) ⟶ 𝔐.X} (hc : genPt 𝔐.ξ ⤳ centre z) {y₀ : Sp L ⟶ Xo.XF c}
    (hz : z ≫ 𝔐.f = y₀ ≫ Y.j) (h : genPt (Z.ξ₀ ≫ Y.j) ⤳ 𝔐.f (centre z)) {Λ : Lat (Z.ξ₀ ≫ Y.j) Z.V} {V : Lat 𝔐.ξ 𝔐.Li}
    {n : ℕ} {b : Fin n → Z.V} (hb : Λ.IsFrameAt b ⟨𝔐.f (centre z), h⟩)
    (hV : V ⟨centre z, hc⟩ = Λ.pull 𝔐.ξ 𝔐.f j ⟨centre z, hc⟩) {v : Vecs y₀ n} (hv : Rep.IsValFam Z y₀ b v)
    {σ : 𝓞 E →+* L} (hve : IsEigFrame Xo.univ.t.act (under y₀) σ v) {bp : Fin n → 𝔐.Li}
    (hbp : V.IsFrameAt bp ⟨centre z, hc⟩) {vb : Fin n → (epsAt z ⟶ 𝔐.t.G)} (hvb : ∀ k, 𝔐.M.ValAt z (bp k) (vb k)) :
    ∃ (d : Ω) (r : L) (A : Matrix (Fin n) (Fin n) L) (v' : Vecs y₀ n), r * A.det = 1 ∧ ValAt 𝔐.ξ z d r ∧
      exteriorPower.ιMulti Ω n (fun k => j (b k)) = d • exteriorPower.ιMulti Ω n bp ∧
      IsEigFrame Xo.univ.t.act (under y₀) σ v' ∧ (∀ k, IsComb (A k) v (v' k)) ∧ ∀ k, Tied 𝔐 z y₀ (vb k) (v' k) := by sorry
