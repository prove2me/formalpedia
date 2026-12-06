-- Prove2me | Theorems.hex_84.hex_b0.Thm_P2M_LevelTowerAlt_Comparison__core_4c2bf7e6e955
-- name    : P2M_LevelTowerAlt_Comparison__core_4c2bf7e6e955
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:00:06.025459+00:00
-- url     : https://prove2.me/theorems/84b01cec-cb6f-5dc2-8768-df064bb16686
-- title:
--   P2 M Level Tower Alt Comparison  core 4c2bf7e6e955: P2 M Level Tower Alt Comparison  core 4c2bf7e6e955
-- statement:
--   The P2 M Level Tower Alt Comparison  core 4c2bf7e6e955 construction uses the P2 M Level Tower Alt Comparison  core 4c2bf7e6e955 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RootIdxLast.lean#L121-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RootIdxLast.lean#L121-L249

import Definitions.hex_7a.hex_bd.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdSqrtLead
import Definitions.hex_69.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DetLatticeFlagTensorStatement
import Definitions.hex_84.hex_75.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RootIdxLast
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_aa.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_core
import Theorems.hex_6d.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_core
import Theorems.hex_3d.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_core
import Theorems.hex_8e.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_core
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ} {Ω : Type} [Field Ω]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem P2M_LevelTowerAlt_Comparison__core_4c2bf7e6e955 (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag) (hB : Birational y) {e : CMType H × Fin (D.p + D.q) → Ω}
    (L : CMType H × Fin (D.p + D.q) → HermLine J) (hR : Fl.RootLines (fun r => (L r).a) e)
    (hH : ∀ r, Fl.IsHodgeLine r (e r) (L r))
    {X₂ : Scheme.{0}} (t₂ : SAB H X₂) {Ω₂ : Type} [Field Ω₂] {ξ₂ : Sp Ω₂ ⟶ X₂} (hξ₂ : IsCptGen ξ₂)
    {K₂ : Type} [Fintype K₂] {J₂ : K₂ → Type} [∀ k, Fintype (J₂ k)] {y₂ : (Σ k, J₂ k) → Ω₂}
    (hcov : ∀ p : Cpt ξ₂, ∃ c, InChart ξ₂ (fun c' : (k : K₂) → J₂ k => ∏ k, y₂ ⟨k, c' k⟩) c p)
    {Li₂ : Type} [AddCommGroup Li₂] [Module Ω₂ Li₂] (M₂ : LieModel t₂.G ξ₂ Li₂) (V₂ : CMType H → Lat ξ₂ Li₂)
    {g : 𝔐.X ⟶ X₂} {i : Ω₂ →+* Ω} (hd : GlobalTheory.CompanionTheory.Ar.Dominates 𝔐.ξ ξ₂ g i) (m : SABMap 𝔐.t t₂ g) (j : Li₂ →+ 𝔐.Li)
    (hj : IsExtOver i j)
    (hpt : ∀ a, (𝔐.M.pt (j a)).left ≫ m.φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M₂.pt a).left)
    (hV : ∀ τ, 𝔐.V (.inr τ) = (V₂ τ).pull 𝔐.ξ g j) (U : CMType H → Submodule Ω₂ Li₂) (hvb : ∀ τ, (V₂ τ).IsVB D.q (U τ))
    {n : ℕ} (hn : n = D.q) (s : CMType H → Fin n → Li₂) (hs : ∀ τ, LinearIndependent Ω₂ (s τ)) (hsU : ∀ τ k, s τ k ∈ U τ)
    (A₂ : HermLine J₂) (e₀ : Ω₂)
    (hdeg : (Lat.tens (fun τ => detLat (V₂ τ) (s τ)) fun _ => -1).IsDegOn Set.univ y₂ A₂.a e₀)
    {κ : K₂ → K} {v : (Σ k, J₂ k) → Σ k, J k} (hv : IsBlockMap κ v) (hy : ∀ q, y (v q) = i (y₂ q))
    (hmet : ∀ (z : Sp ℂ ⟶ 𝔐.X) (w : (Σ k, J k) → ℂ), CoordsAt 𝔐.ξ y z w → 𝔐.Interior z →
      ∃ (h : genPt ξ₂ ⤳ centre (z ≫ g)) (b : CMType H → Fin n → Li₂) (T : CMType H → Matrix (Fin n) (Fin n) Ω₂)
        (Γ : CMType H → Matrix (Fin n) (Fin n) ℂ),
        (∀ τ, (V₂ τ).IsFrameAt (b τ) ⟨centre (z ≫ g), h⟩ ∧ (∀ k, b τ k = ∑ k', T τ k' k • s τ k') ∧
          M₂.GramAt t₂.PP.L (z ≫ g) (b τ) (Γ τ) ∧ (Γ τ).PosDef) ∧
        SecNorm ξ₂ y₂ A₂ e₀ (z ≫ g) (fun p => w (v p)) (∏ τ, (T τ).det)⁻¹ (∏ τ, Real.sqrt (Γ τ).det.re)⁻¹)
    (A A' : HermLine J) (ha : A.a = ∑ a, (L (lastRoot D a)).a) (hh : ∀ w, A.h w = ∏ a, (L (lastRoot D a)).h w)
    (hA' : IsPullHerm κ v A₂ A') :
    IsoLineOn (mCoordIdeal y) {w | ∃ z : Sp ℂ ⟶ 𝔐.X, CoordsAt 𝔐.ξ y z w ∧ 𝔐.Interior z} A A' := by sorry

alias «LevelTowerAlt».«Comparison₂».«core» := P2M_LevelTowerAlt_Comparison__core_4c2bf7e6e955
