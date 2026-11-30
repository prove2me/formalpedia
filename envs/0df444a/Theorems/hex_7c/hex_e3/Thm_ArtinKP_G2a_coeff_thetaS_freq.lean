-- Prove2me | Theorems.hex_7c.hex_e3.Thm_ArtinKP_G2a_coeff_thetaS_freq
-- name    : ArtinKP.G2a.coeff_thetaS_freq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T10:07:22.923007+00:00
-- url     : https://prove2.me/theorems/7ce399cd-815d-46ea-94ec-a7abea8c7156
-- title:
--   ArtinKP.G2a.coeff_thetaS_freq: intermediate lemma of the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ArtinPrimitiveRoots.exists_cutoff_exists_tsum_thetaWhittaker_sub_tsum_weylWhittaker_rotInvariant`, carved for this platform from the Lean development *the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)* by the submitter, written with Claude. The statement and its proof are that development's. It formalizes part of the proof of Theorem 1.2 of OpenAI's paper *Primitive roots for every admissible integer base* (2026; github.com/openai/math, family 029), the step that rests on the cubic theta function of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ArtinKP.G2a`, with `open scoped ComplexConjugate Topology MatrixGroups`, `open MeasureTheory Set NumberField Filter IsDedekindDomain ArtinPrimitiveRoots`, `open ArtinKP.A ArtinKP.S ArtinKP.B ArtinKP.RF ArtinKP.X ArtinKP.B1 ArtinKP.C5 ArtinKP.N`):
--
--   ```lean
--   theorem coeff_thetaS_freq (hE : ThmE hG hz6 g P) (ν : {ν : SInt 𝔪 // ν ≠ 0})
--       (hν : T.freq ((ν : SInt 𝔪) : F) ∈ dualLat Γ) :
--       ∫ Q in X.box n, conj (stripFn D (T.freq ((ν : SInt 𝔪) : F)) φ Q) * thetaS hG hz6 Φ Q
--           ∂X.vol F = T.tau hG hz6 Φ (ν : SInt 𝔪) * T.Wc D n φ ((ν : SInt 𝔪) : F) (4 / 3)
--   ```
--
--   **Definitions.** The statement is written with `ArtinKP.A.CubicPkg` and `ArtinKP.A.Good` (definitions bundle `ArtinKPB000` of this split); `ArtinKP.S.GSection` and `ArtinKP.S.GSection.twist` (definitions bundle `ArtinKPB002` of this split); `ArtinKP.X.H3`, `ArtinKP.X.X` and `ArtinKP.X.X.box` (definitions bundle `ArtinKPB005` of this split); `ArtinKP.X.H3.instMeasurableSpace` and `ArtinKP.X.X.vol` (definitions bundle `ArtinKPB006` of this split); `ArtinKP.C5.Inv`, `ArtinKP.RF.stripFn`, `ArtinKP.T.Wc`, `ArtinKP.T.freq`, `ArtinKP.T.tau`, `ArtinKP.X.GammaN` and `ArtinKP.X.GammaN.shift` (definitions bundle `ArtinKPB015` of this split); `ArtinKP.G2a.ThmE`, `ArtinKP.G2a.thetaS` and `ArtinKP.RF.dualLat` (definitions bundle `ArtinKPB017` of this split).
--
--   **Used by.** The proof of `ArtinKP.G2a.thetaT_translate` of this split imports it.
-- source:
--   the submitter, written with Claude, the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function); after part of the proof of Theorem 1.2 of OpenAI's paper *Primitive roots for every admissible integer base* (2026; github.com/openai/math, family 029), the step that rests on the cubic theta function of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142

import Mathlib
import Definitions.hex_31.hex_bc.Def_ArtinHecke
import Definitions.hex_22.hex_64.Def_ArtinHeckeLocalCoeff
import Definitions.hex_36.hex_b3.Def_ArtinHeckePoissonLocal
import Definitions.hex_a4.hex_97.Def_ArtinHeckeProbe
import Definitions.hex_0a.hex_76.Def_ArtinHeckeSModel
import Definitions.hex_2e.hex_d3.Def_ArtinHeckeTheta
import Definitions.hex_15.hex_29.Def_DedekindDomain_Completion_BaseChange
import Definitions.hex_24.hex_a2.Def_ExtCitation_LocalLevelResidues
import Definitions.hex_ad.hex_ac.Def_IsDedekindDomain_FiniteUnitIdeles
import Definitions.hex_12.hex_c8.Def_IsDedekindDomain_FiniteUnitIdelesOutside
import Definitions.hex_12.hex_00.Def_LanglandsTunnell_ArtinCoreCTM
import Definitions.hex_5a.hex_93.Def_M4aHerbrand_GenuineDescent
import Definitions.hex_4c.hex_79.Def_M4aHerbrand_IdeleClassVocab
import Definitions.hex_2a.hex_4f.Def_M4aHerbrand_SIdeleClassGroup
import Definitions.hex_9f.hex_b3.Def_NormIndex_AdmissibleExpOfDegree
import Definitions.hex_69.hex_ff.Def_NumberField_ArchimedeanIdeleModule
import Definitions.hex_8d.hex_3f.Def_NumberField_PlaceDecompositionAction
import Definitions.hex_c8.hex_4b.Def_NumberField_TateGlobalZeta
import Definitions.hex_fc.hex_0d.Def_ArtinKPB017

section

attribute [-instance] _root_.ArtinKP.N2.levelGroup_finiteIndex

open scoped ComplexConjugate Topology MatrixGroups
open MeasureTheory Set NumberField Filter IsDedekindDomain ArtinPrimitiveRoots

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArtinKP.G2a

open ArtinKP.A ArtinKP.S ArtinKP.B ArtinKP.RF ArtinKP.X ArtinKP.B1 ArtinKP.C5 ArtinKP.N

noncomputable section

variable {F : Type*} [Field F] [NumberField F] {𝔪 : Ideal (𝓞 F)}
variable {ι : F →+* ℂ} {P : CubicPkg F}

variable [IsTotallyComplex F]

variable (hG : Good 𝔪) {z6 : 𝓞 F} (hz6 : IsPrimitiveRoot z6 6)

section strip

variable (Φ : GSection ι P 𝔪) (Γ : Subgroup (SL(2, 𝓞 F))) [Γ.FiniteIndex]
  (hΓ : Inv Γ (Φ.twist hG hz6)) {D : Set (InfinitePlace F → ℂ)} (hD : MeasurableSet D)
  (hfund : ∀ x : InfinitePlace F → ℂ, ∃! γ : GammaN Γ, (fun w => x w + GammaN.shift γ w) ∈ D)
  {n : ℕ} (hb : ∀ x ∈ D, ∀ w, ‖x w‖ ≤ n) {ν' : InfinitePlace F → ℂ} (hν' : ν' ∈ dualLat Γ)
  {φ : (InfinitePlace F → ℝ) → ℂ} (hφ : Measurable φ) (hφ1 : ∀ v, ‖φ v‖ ≤ 1)

variable {hG hz6} {g : AllowedGen ι 𝔪}

include hΓ hD hfund hb hφ hφ1 in
theorem coeff_thetaS_freq (hE : ThmE hG hz6 g P) (ν : {ν : SInt 𝔪 // ν ≠ 0})
    (hν : T.freq ((ν : SInt 𝔪) : F) ∈ dualLat Γ) :
    ∫ Q in X.box n, conj (stripFn D (T.freq ((ν : SInt 𝔪) : F)) φ Q) * thetaS hG hz6 Φ Q
        ∂X.vol F = T.tau hG hz6 Φ (ν : SInt 𝔪) * T.Wc D n φ ((ν : SInt 𝔪) : F) (4 / 3) := by
  sorry

end strip

end

end ArtinKP.G2a
end
