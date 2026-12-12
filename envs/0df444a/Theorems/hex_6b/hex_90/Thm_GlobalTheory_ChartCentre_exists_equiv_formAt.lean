-- Prove2me | Theorems.hex_6b.hex_90.Thm_GlobalTheory_ChartCentre_exists_equiv_formAt
-- name    : GlobalTheory.ChartCentre.exists_equiv_formAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:24:35.188524+00:00
-- url     : https://prove2.me/theorems/6b903923-dd26-526d-af1b-7bcc03364011
-- title:
--   Chart Centre: exists equiv form At
-- statement:
--   The Chart Centre construction uses the exists equiv form At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundaryEtaleStalkUnif.lean#L14-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundaryEtaleStalkUnif.lean#L14-L111

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_3d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrPointBoundaryCompatible
import Definitions.hex_82.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryEtaleStalkUnif
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.ChartCentre
open GlobalTheory.TraitChartForm

theorem GlobalTheory.ChartCentre.exists_equiv_formAt {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (ξ : Sp R ⟶ Z.X)
    (tR : SAB H (Sp R)) (mR : SABMap tR Z.t ξ) (PR : PELUnif (maximalIdeal R) tR) (hCN : IsCN R) (hTor : PR.TorsionIso)
    (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (hW : CDvr W) (ϖ : W) (hϖ : Irreducible ϖ) (χ : Sp W ⟶ Z.X)
    (t : SAB H (Sp W)) (mt : SABMap t Z.t χ) (P : PELUnif (maximalIdeal W) t)
    (hr : Set.range (jK W ≫ χ) ⊆ Set.range Z.j) (be : LinearMap.BilinForm ℤ P.D.toPre.X)
    (hmon : IsMonomial P.D.toPre ![ϖ] ![be]) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (hV : CDvr V)
    (f : W →+* V) (ψ : R →+* V) (hfi : Function.Injective f) (hfl : IsLocalHom f) (hψl : IsLocalHom ψ)
    (hc : spMap f ≫ χ = spMap ψ ≫ ξ) :
    ∃ ε : PR.D.toPre.X ≃ₗ[𝓞 E] P.D.toPre.X, ∀ y, ∃ (r : R) (n : ℕ), PsiCoord PR.D.toPre y r ∧
      be (ε y) (ε y) = 2 * n ∧ Associated (ψ r) (f ϖ ^ n) := by sorry
