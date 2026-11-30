-- Prove2me | Theorems.hex_a6.hex_e2.Thm_GlobalTheory_LatticeCovolumeL2_key
-- name    : GlobalTheory.LatticeCovolumeL2.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:50:56.416451+00:00
-- url     : https://prove2.me/theorems/a6e2ccff-9261-56e3-bae2-de7a5b8818e4
-- title:
--   Lattice Covolume L2: key
-- statement:
--   The Lattice Covolume L2 construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormSumSmul.lean#L107-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormSumSmul.lean#L107-L179

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_15.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLineBasis
import Definitions.hex_d4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormSumSmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.LatticeCovolumeL2

theorem GlobalTheory.LatticeCovolumeL2.key (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (Uw : UnfWit U) [Algebra (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (Ha : HolArc Y σ a χ W Uw.F) (th : a.D₀.P.L.Sec) (Θ : ThetaDat Ha th) (k : U.Comp) (ξ' : Fin r → E)
    (hG : GoodEmb c σ) (hU : IsUnf U) (hξ : ξ' ≠ 0) (h1 : Module.finrank (𝓞 E) a.D₀.X = 1)
    (w : ℂ) (x : (U.X k).dom) (L : (Fin Uw.g → ℂ) ≃ₗ[ℂ] (Fin Uw.g → ℂ))
    (γ : (Uw.F.Di Ha.i).La ≃ₗ[𝓞 E] (Uw.F.Di (Uw.ik k)).La)
    (hL : ∀ v, Uw.Pm k x (γ v) = L (Ha.Pw w v))
    (hγ : ∀ v v', (Uw.F.Di (Uw.ik k)).EF (γ v) (γ v') = (Uw.F.Di Ha.i).EF v v')
    (t : (Uw.F.Di Ha.i).La) (ht : ∀ v', Ha.y v' = 0 → (Uw.F.Di Ha.i).EF t v' = 0)
    (htξ : (Uw.φ k (γ t) : Fin r → E) = ξ') :
    Fintype.card {k // k ∈ Θ.S} = Module.finrank ℚ E ∧ ∃ b : {k // k ∈ Θ.S} → E,
      (∀ e : E, e • ξ' ∈ (U.X k).Λ ↔ e ∈ Submodule.span ℤ (Set.range b)) ∧
      (((Θ.τ w).map Complex.im).submatrix (fun k : {k // k ∉ Θ.S} => k.1) (fun k : {k // k ∉ Θ.S} => k.1)).det =
        |((Algebra.discr ℚ b : ℚ) : ℝ)| * (∏ τ, (((U.X k).tt ξ' x.1 τ)⁻¹ / 2)) ^ 2 * ((Θ.τ w).map Complex.im).det := by sorry
