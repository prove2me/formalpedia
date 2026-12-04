-- Prove2me | Theorems.hex_9e.hex_dd.Thm_GlobalTheory_ArcDeriv_sumsAt_fderiv
-- name    : GlobalTheory.ArcDeriv.sumsAt_fderiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:53:37.067344+00:00
-- url     : https://prove2.me/theorems/9edd86f8-56a7-5d95-a7b4-0fbb70730b48
-- title:
--   Arc Deriv: sums At fderiv
-- statement:
--   The Arc Deriv construction uses the sums At fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExponentialFamilyDerivSumsAtPeriod.lean#L95-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExponentialFamilyDerivSumsAtPeriod.lean#L95-L171

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_94.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSumsAtHalfCurveFraction
import Definitions.hex_5c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqSpMapOfInjective
import Definitions.hex_e4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentConstantDirectionSpecialisesDerivStatement
import Definitions.hex_f4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTangentConstantCoordsGenericFibreStatement
import Definitions.hex_11.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLevelPointTangentVectorTransportIffStatement
import Definitions.hex_8a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExponentialFamilyDerivSumsAtPeriod
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcDeriv
open TrivSqZeroExt HolHom
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
variable {K F : Type} [CommRing K] [CommRing F] {GX GF Z : Scheme.{0}} {p : GF ⟶ GX} {q : GF ⟶ Sp F}
  {t : GX ⟶ Sp K} {κ : K →+* F}

theorem GlobalTheory.ArcDeriv.sumsAt_fderiv (H : IsPullback p q t (spMap κ)) (bF : F →+* ℂ) (φ : GF ⟶ Z) (U : Z.Opens) (f : Γ(Z, U))
    (Γ : Germs) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (z₀ : V) (n : Sp (DualNumber ℂ⸨X⸩) ⟶ GF)
    (hn : n ≫ q = spMap (algebraMap ℂ⸨X⸩ (DualNumber ℂ⸨X⸩)) ≫ spMap ((algebraMap ℂ ℂ⸨X⸩).comp bF))
    (hU : ⊤ ≤ (n ≫ φ) ⁻¹ᵁ U) (S : ℂ⟦X⟧) (hS : algebraMap ℂ⟦X⟧ ℂ⸨X⸩ S = snd (valR (n ≫ φ) U f))
    {T T₀ : ℝ} (o : Sp (Conv.halfRing T) ⟶ GX)
    (ho : spMap (Conv.halfRing T).val.toRingHom ≫ o = spMap (fstHom ℂ⸨X⸩ ℂ⸨X⸩ ℂ⸨X⸩).toRingHom ≫ n ≫ p)
    (e : ℂ → V → (Sp ℂ ⟶ GX))
    (he : ∀ (w : ℂ) (hw : T < w.im), T₀ < w.im → HolAt (e w) 0 ∧ e w 0 = spMap (Conv.ev T w hw).toRingHom ≫ o ∧
      ∃ ν : Sp (DualNumber (Γ.R w)) ⟶ GX, spMap (dualMapR (Γ.R w).val.toRingHom) ≫ ν = n ≫ p ∧
        IsDerivAt (e w) 0 z₀ (spMap (dualMapR (Γ.ev w).toRingHom) ≫ ν)) :
    ∃ T' : ℝ, ∀ w : ℂ, T' < w.im → ∀ c : V → (Sp ℂ ⟶ GF), (∀ z, c z ≫ p = e w z ∧ c z ≫ q = spMap bF) →
      SumsAt S w (fderiv ℂ (fun z => valAt' (c z ≫ φ) U f) 0 z₀) := by sorry
