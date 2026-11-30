-- Prove2me | Theorems.hex_d1.hex_86.Thm_ArtinKP_N_cf_theta_translate
-- name    : ArtinKP.N.cf_theta_translate
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T10:10:33.579002+00:00
-- url     : https://prove2.me/theorems/d1861dcf-e4c4-4bff-99d2-774d41421d77
-- title:
--   ArtinKP.N.cf_theta_translate: intermediate lemma of the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ArtinPrimitiveRoots.exists_cutoff_exists_tsum_thetaWhittaker_sub_tsum_weylWhittaker_rotInvariant`, carved for this platform from the Lean development *the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)* by the submitter, written with Claude. The statement and its proof are that development's. It formalizes part of the proof of Theorem 1.2 of OpenAI's paper *Primitive roots for every admissible integer base* (2026; github.com/openai/math, family 029), the step that rests on the cubic theta function of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ArtinKP.N`, with `open scoped MatrixGroups ComplexConjugate ENNReal Topology InnerProductSpace`, `open MeasureTheory Set NumberField Filter IsDedekindDomain ArtinPrimitiveRoots Metric`, `open ArtinKP.A ArtinKP.S ArtinKP.X ArtinKP.B1 ArtinKP.B ArtinKP.C5 ArtinKP.K ArtinKP.RF`):
--
--   ```lean
--   theorem cf_theta_translate (Pk : CubicPkg F) (hG : Good 𝔪) {z6 : 𝓞 F}
--       (hz6 : IsPrimitiveRoot z6 6) (σ : SL(2, SInt 𝔪)) {Γ Γ' : Subgroup (SL(2, 𝓞 F))}
--       [Γ.FiniteIndex] [Γ'.FiniteIndex] {Ψ : TSection ι 𝔪} (hΓ : Inv Γ Ψ)
--       (hΓ' : Inv Γ' (TSection.translate Pk hG hz6 σ Ψ))
--       (hE : ∀ s : ℂ, 2 < s.re → EisEigen Ψ s)
--       (hE' : ∀ s : ℂ, 2 < s.re → EisEigen (TSection.translate Pk hG hz6 σ Ψ) s)
--       {D : Set (InfinitePlace F → ℂ)} {n n' : ℕ} (hD : Cell Γ' D n) (hn : 1 ≤ n)
--       (hD' : Cell Γ' D n') {φ : (InfinitePlace F → ℝ) → ℂ} (hφ : Measurable φ)
--       (hφ1 : ∀ v, ‖φ v‖ ≤ 1) :
--       cf D n' φ (fun Q => X.lift Γ (theta Γ Ψ) (toF 𝔪 σ⁻¹ • Q))
--         = zRes Γ' (TSection.translate Pk hG hz6 σ Ψ) D n * cf D n' φ (htC (2 / 3))
--   ```
--
--   **Definitions.** The statement is written with `ArtinKP.A.CubicPkg`, `ArtinKP.A.Good` and `ArtinKP.A.toF` (definitions bundle `ArtinKPB000` of this split); `ArtinKP.S.TSection` and `ArtinKP.S.TSection.translate` (definitions bundle `ArtinKPB002` of this split); `ArtinKP.X.X` and `ArtinKP.X.instMulActionSpecialLinearGroupFinOfNatNatX` (definitions bundle `ArtinKPB005` of this split); `ArtinKP.X.X.lift` (definitions bundle `ArtinKPB011` of this split); `ArtinKP.C5.EisEigen`, `ArtinKP.C5.Inv`, `ArtinKP.C5.theta` and `ArtinKP.N.cf` (definitions bundle `ArtinKPB015` of this split); `ArtinKP.N.Cell`, `ArtinKP.N.htC` and `ArtinKP.N.zRes` (definitions bundle `ArtinKPB017` of this split).
--
--   **Used by.** The proofs of `ArtinKP.N2.cusp_integral_eq_zero` and `ArtinKP.N2.theta_eq_zero_iff_forall_zPsi_translate_eq_zero` of this split import it.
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
import Definitions.hex_fc.hex_0d.Def_ArtinKPB017

section

attribute [-instance] _root_.ArtinKP.F.instAddCommMonoidTSection _root_.ArtinKP.N2.levelGroup_finiteIndex _root_.ArtinPrimitiveRoots.L3X.instDiscrSFin

open scoped MatrixGroups ComplexConjugate ENNReal Topology InnerProductSpace
open MeasureTheory Set NumberField Filter IsDedekindDomain ArtinPrimitiveRoots Metric

set_option autoImplicit false
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false

namespace ArtinKP.N

open ArtinKP.A ArtinKP.S ArtinKP.X ArtinKP.B1 ArtinKP.B ArtinKP.C5 ArtinKP.K ArtinKP.RF

noncomputable section

variable {F : Type*} [Field F] [NumberField F] [IsTotallyComplex F] {𝔪 : Ideal (𝓞 F)}
  {ι : F →+* ℂ}

theorem cf_theta_translate (Pk : CubicPkg F) (hG : Good 𝔪) {z6 : 𝓞 F}
    (hz6 : IsPrimitiveRoot z6 6) (σ : SL(2, SInt 𝔪)) {Γ Γ' : Subgroup (SL(2, 𝓞 F))}
    [Γ.FiniteIndex] [Γ'.FiniteIndex] {Ψ : TSection ι 𝔪} (hΓ : Inv Γ Ψ)
    (hΓ' : Inv Γ' (TSection.translate Pk hG hz6 σ Ψ))
    (hE : ∀ s : ℂ, 2 < s.re → EisEigen Ψ s)
    (hE' : ∀ s : ℂ, 2 < s.re → EisEigen (TSection.translate Pk hG hz6 σ Ψ) s)
    {D : Set (InfinitePlace F → ℂ)} {n n' : ℕ} (hD : Cell Γ' D n) (hn : 1 ≤ n)
    (hD' : Cell Γ' D n') {φ : (InfinitePlace F → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ1 : ∀ v, ‖φ v‖ ≤ 1) :
    cf D n' φ (fun Q => X.lift Γ (theta Γ Ψ) (toF 𝔪 σ⁻¹ • Q))
      = zRes Γ' (TSection.translate Pk hG hz6 σ Ψ) D n * cf D n' φ (htC (2 / 3)) := by
  sorry

end

end ArtinKP.N
end
