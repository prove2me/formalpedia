-- Prove2me | Theorems.hex_91.hex_87.Thm_GlobalTheory_CellPw_bInt_of_mem
-- name    : GlobalTheory.CellPw.bInt_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:24:08.963513+00:00
-- url     : https://prove2.me/theorems/918765d6-27ea-54b8-9add-3f1f2ef2311c
-- title:
--   Cell Pw: b Int of mem
-- statement:
--   The Cell Pw construction uses the b Int of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CellIdentityRankinSelbergTorusTranslate.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CellIdentityRankinSelbergTorusTranslate.lean#L35-L45

import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_91.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowSubSingleNotMemLatticeOfNegExponentStatement
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowDiagonalMulMemLatticeIffStatement
import Definitions.hex_c4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMirabolicWhittakerReductionCellStatement
import Definitions.hex_05.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdeleModuleDetDiagonalUniformiserMulStatement
import Definitions.hex_5d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalLocalFactorNormSqStatement
import Definitions.hex_c0.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellIdentityRankinSelbergTorusTranslate
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal nonZeroDivisors Classical
noncomputable section
open GlobalTheory GlobalTheory.CellPw
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CellPw.bInt_of_mem [IsTotallyComplex E] {a : ℕ} (ℓ : Fin a) (F : GA E a → ℂ) (Φ : (Fin a → Cinf E) → ℂ)
    (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (η : Fin a → Af E) (x : ℝ) (h : GA E a)
    (hm : (fun i => pFin E (h.val ℓ i)) - η ∈ GlobalTheory.ThetaPoisson.latt a J) :
    GlobalTheory.RSCell.bInt ℓ F Φ J η x h =
      ENNReal.ofReal (‖GlobalTheory.JSW.whit F (h * (infGL E a (GlobalTheory.RSTheta.rowGL ℓ (fun i => pInf E (h.val ℓ i))))⁻¹)‖ ^ 2 *
        ‖Φ (fun i => pInf E (h.val ℓ i))‖ * (ideleModule E (GeneralLinearGroup.det h) : ℝ) ^ x) := by sorry
