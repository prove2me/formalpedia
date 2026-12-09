-- Prove2me | Theorems.hex_7c.hex_10.Thm_GlobalTheory_ShFam_ChartValue_exists_evR_eq_of_tri
-- name    : GlobalTheory.ShFam.ChartValue.exists_evR_eq_of_tri
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:10:36.522913+00:00
-- url     : https://prove2.me/theorems/7c10a1fb-95de-5e41-9dc5-61581cd86d14
-- title:
--   Chart Value: exists ev R eq of tri
-- statement:
--   The Chart Value construction uses the exists ev R eq of tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenframeGenericAffineOpen.lean#L23-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenframeGenericAffineOpen.lean#L23-L65

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_da.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseChange
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ChartValue
open GlobalTheory.ShFam.OpenReg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β}

theorem GlobalTheory.ShFam.ChartValue.exists_evR_eq_of_tri {R : Type} [CommRing R] [IsLocalRing R] [Algebra c.F R] (xF : Sp R ⟶ Xo.XF c)
    (hs : xF ≫ pullback.snd _ _ = spMap (algebraMap c.F R)) {x : Sp R ⟶ Z.X} (hx : xF ≫ Z.jQ ≫ pullback.fst _ _ = x)
    (f : EigFrame Z (algebraMap c.F R) x) {ex : Ix Dw → ℤ} (hex : ex none = 0) {g : Rul Xo c}
    (hg : g ∈ GlobalTheory.AllWt.secZ Xo c ex) :
    ∃ a : R, ∀ (K : Type) [CommRing K] [IsLocalRing K] [Algebra c.F K] (ψ : R →ₐ[c.F] K)
      (v0 : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber K) ⟶ Z.t.G.left))
      (t : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Kˣ) (y0 : FrPt Xo c K),
      (∀ τ i, ∃ cf : Fin (Dw.mult τ) → K, cf i = t τ i ∧ (∀ k, i < k → cf k = 0) ∧
        IsCombAtG Z.t (spMap ψ.toRingHom ≫ x) (fun k => spMap (dualMap ψ.toRingHom) ≫ f.v τ k) cf (v0 τ i)) →
      GlobalTheory.AllWt.ptF y0 = spMap ψ.toRingHom ≫ xF →
      (∀ τ i, ∃ w : Sp (DualNumber K) ⟶ Z.oF.t.G.left,
        w ≫ Z.oF.t.G.hom = spMap (algebraMap K (DualNumber K)) ≫ GlobalTheory.AllWt.ptF y0 ∧
          w ≫ Z.m0.toSABMap.φ = y0.u τ i ∧ w ≫ Z.m.φ = v0 τ i) →
      evR Xo c g y0 = ((∏ k : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)), t k.1 k.2 ^ ex (some k) : Kˣ) : K) * ψ a := by sorry
