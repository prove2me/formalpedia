-- Prove2me | Theorems.hex_da.hex_1a.Thm_GlobalTheory_DefiniteBCGood_good_of_isSpehQuot
-- name    : GlobalTheory.DefiniteBCGood.good_of_isSpehQuot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:04:31.551519+00:00
-- url     : https://prove2.me/theorems/da1a1a69-4106-55c2-b85f-8929a39aa50d
-- title:
--   Definite BCGood: good of is Speh Quot
-- statement:
--   The Definite BCGood construction uses the good of is Speh Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeDefiniteGeneralOfOld.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeDefiniteGeneralOfOld.lean#L34-L51

import Mathlib
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_1d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToralOfIsSphericalLocProd
import Definitions.hex_d2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodToralTwistStable
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistRecCompatible
import Definitions.hex_4f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BzfinHolds
import Definitions.hex_fe.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonFactorRecCompatible
import Definitions.hex_9f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneCharpolyTwistSpecial
import Definitions.hex_70.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProductStatement
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsSpehProduct
import Definitions.hex_05.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasSatakeOfUnrT
import Definitions.hex_a0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalOfLocalLanglands
import Definitions.hex_f2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DivisibleGroupTowerCompatibility
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspReadGIffCuspReadT
import Definitions.hex_43.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteGeneralOfOld
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC GlobalTheory.RecT
open GlobalTheory GlobalTheory.DefiniteBCGood
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.SmGL GlobalTheory.LocGL
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.DefiniteBCGood.good_of_isSpehQuot {a d N : ℕ} (h : ∑ _ : Fin d, a = N) {w : HeightOneSpectrum (𝓞 E)} (σ : LocIrr w a)
    (σ' : LocIrr w N) (hd : 1 ≤ d) (hq : IsSpehQuot h σ σ') (hG : Good (GlobalTheory.BCSupport.clsOf σ')) :
    Good (GlobalTheory.BCSupport.clsOf σ) := by sorry
