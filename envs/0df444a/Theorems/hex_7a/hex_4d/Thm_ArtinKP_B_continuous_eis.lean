-- Prove2me | Theorems.hex_7a.hex_4d.Thm_ArtinKP_B_continuous_eis
-- name    : ArtinKP.B.continuous_eis
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T09:41:36.889653+00:00
-- url     : https://prove2.me/theorems/7a4d6ca2-f3bf-405e-b0fa-c15baefc64b8
-- title:
--   ArtinKP.B.continuous_eis: intermediate lemma of the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ArtinPrimitiveRoots.exists_cutoff_exists_tsum_thetaWhittaker_sub_tsum_weylWhittaker_rotInvariant`, carved for this platform from the Lean development *the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)* by the submitter, written with Claude. The statement and its proof are that development's. It formalizes part of the proof of Theorem 1.2 of OpenAI's paper *Primitive roots for every admissible integer base* (2026; github.com/openai/math, family 029), the step that rests on the cubic theta function of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ArtinKP.B`, with `open scoped MatrixGroups`, `open NumberField IsDedekindDomain ArtinPrimitiveRoots`, `open ArtinKP.A ArtinKP.S ArtinKP.X ArtinKP.B1`):
--
--   ```lean
--   theorem continuous_eis (h𝔪 : 𝔪 ≠ ⊥) (Ψ : TSection ι 𝔪) {s : ℂ} (hs : 2 < s.re) :
--       Continuous fun Q : X F => eis Ψ s Q
--   ```
--
--   **Definitions.** The statement is written with `ArtinKP.S.TSection` (definitions bundle `ArtinKPB002` of this split); `ArtinKP.X.H3`, `ArtinKP.X.X` and `ArtinKP.X.H3.instTopologicalSpace` (definitions bundle `ArtinKPB005` of this split); `ArtinKP.B.eis` (definitions bundle `ArtinKPB015` of this split).
--
--   **Used by.** The proofs of `ArtinKP.B.fourier_coeff`, `ArtinKP.F.U_coeff`, `ArtinKP.F.const_adm`, `ArtinKP.F.mD_restrict`, `ArtinKP.F.zPsi_add`, `ArtinKP.F.zPsi_smul`, `ArtinKP.F.zPsi_translate_nMat`, `ArtinKP.G2a.integral_strip_term`, `ArtinKP.G2a.thetaS_smul_gammaN`, `ArtinKP.N2.mD_eq_of_le`, `ArtinKP.N.cf_eis`, `ArtinKP.N.coeff_resPart_add_hInt`, `ArtinKP.N.integral_box_theta_eq_of_tendsto_ray`, `ArtinKP.T.coeffFunctional_theta_twist_eq`, `ArtinKP.T.hasResOn_kubota_aSer`, `ArtinKP.T.integral_theta_of_hasCoefT`, `ArtinKP.T.resSlit_add_of_seed` and `ArtinKP.T.resSlit_mul_of_seed` of this split import it.
-- source:
--   the submitter, written with Claude, the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function); after part of the proof of Theorem 1.2 of OpenAI's paper *Primitive roots for every admissible integer base* (2026; github.com/openai/math, family 029), the step that rests on the cubic theta function of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142

import Mathlib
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
import Definitions.hex_c3.hex_d1.Def_ArtinKPB015

section

attribute [-instance] _root_.ArtinKP.X.instContinuousConstSMulSubgroup _root_.ArtinKP.X.instIsFiniteMeasureOnCompactsXVol _root_.ArtinKP.X.instIsFiniteMeasureXRestrictVolBox

set_option autoImplicit false
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false

open scoped MatrixGroups
open NumberField IsDedekindDomain ArtinPrimitiveRoots

noncomputable section

namespace ArtinKP.B

open ArtinKP.A ArtinKP.S ArtinKP.X ArtinKP.B1

variable {F : Type*} [Field F] [NumberField F] {𝔪 : Ideal (𝓞 F)} {ι : F →+* ℂ}

section analytic

variable [IsTotallyComplex F]

theorem continuous_eis (h𝔪 : 𝔪 ≠ ⊥) (Ψ : TSection ι 𝔪) {s : ℂ} (hs : 2 < s.re) :
    Continuous fun Q : X F => eis Ψ s Q := by
  sorry

end analytic

end ArtinKP.B
end
end
