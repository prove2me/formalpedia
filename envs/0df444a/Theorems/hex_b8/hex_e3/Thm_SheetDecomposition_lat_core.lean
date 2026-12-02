-- Prove2me | Theorems.hex_b8.hex_e3.Thm_SheetDecomposition_lat_core
-- name    : SheetDecomposition.lat_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:27:41.414172+00:00
-- url     : https://prove2.me/theorems/b8e3a3fd-eae0-5f3b-8531-b4c639f0afe7
-- title:
--   Sheet Decomposition: lat core
-- statement:
--   The Sheet Decomposition construction uses the lat core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushLat.lean#L43-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushLat.lean#L43-L112

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_8c.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparison
import Definitions.hex_27.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsCompatibleGeneric
import Definitions.hex_db.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstantsGenericPointStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDominantHodgeStatement
import Definitions.hex_dd.hex_90.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushLat
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.CptStalk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {Ω₀ : Type} [Field Ω₀] {ξ₀ : Sp Ω₀ ⟶ Y.X} {Li₀ : Type}
  [AddCommGroup Li₀] [Module Ω₀ Li₀] (M₀ : LieModel Y.t.G ξ₀ Li₀) (ρ₀ : 𝓞 E →+* Module.End Ω₀ Li₀) (cst₀ : c.F →+* Ω₀)
  (b : ∀ s, Fin (labelRk D s) → Li₀)
variable {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem SheetDecomposition.lat_core (𝔐 : HodgeCpt Y S y) (ψ : Ω₀ →+* Ω) (j : Li₀ →+ 𝔐.Li) (hg : IsCptGen ξ₀)
    (hd : GlobalTheory.CompanionTheory.Ar.Dominates 𝔐.ξ ξ₀ 𝔐.f ψ) (hs : ξ₀ ≫ Y.s = spMap (cst₀.comp (algebraMap (𝓞 c.F) c.F)))
    (hact : M₀.IsActOf Y.t.act.act ρ₀)
    (hj : ∀ e, (𝔐.M.pt (j e)).left ≫ 𝔐.m.φ = spMap (dualMap ψ) ≫ (M₀.pt e).left)
    (hb : ∀ s, LinearIndependent Ω₀ (b s) ∧ Submodule.span Ω₀ (Set.range (b s)) = eigSp ρ₀ (cst₀.comp (labelEmb c s))) :
    (∀ s, LinearIndependent Ω (fun m => j (b s m)) ∧ Submodule.span Ω (Set.range fun m => j (b s m)) = 𝔐.Vgen s) ∧
      ∀ q : Cpt 𝔐.ξ, (∀ p : ℕ, p.Prime → ¬ InFibre 𝔐.ξ p q) → ∀ s, 𝔐.V s q = Submodule.span (regAt 𝔐.ξ q)
        {w | ∃ a ∈ coordSet M₀ ρ₀ cst₀ b s (𝔐.f q.1), w = ∑ m, ψ (a m) • j (b s m)} := by sorry
