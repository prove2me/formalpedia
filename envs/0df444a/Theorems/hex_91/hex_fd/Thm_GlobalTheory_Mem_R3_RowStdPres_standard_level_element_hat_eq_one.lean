-- Prove2me | Theorems.hex_91.hex_fd.Thm_GlobalTheory_Mem_R3_RowStdPres_standard_level_element_hat_eq_one
-- name    : GlobalTheory.Mem.R3.RowStdPres.standard_level_element_hat_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:47:44.499483+00:00
-- url     : https://prove2.me/theorems/91fd9692-af57-51c2-92d9-6c84424cdb45
-- title:
--   Row Std Pres: standard level element hat eq one
-- statement:
--   The Row Std Pres construction uses the standard level element hat eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientMapLevelCharacterEquivariant.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientMapLevelCharacterEquivariant.lean#L64-L73

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CastGLSymmCastGL
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_92.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTupQEqOneIff
import Definitions.hex_f7.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormLevelPrimesIsSplitSet
import Definitions.hex_b9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvReductionMulFlagTranslationMemRowLevelGroupStatement
import Definitions.hex_f8.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelCharacterTranslationEqFlagCharacterStatement
import Definitions.hex_85.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivRowStageUnitaryStandardAdelicStatement
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalUnitaryEquivRowStageCompatStatement
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRowLevelOfReductionMemLevelGroupStatement
import Definitions.hex_c4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientMapLevelCharacterEquivariant
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowStdPres
open Formalism.IndefR.Bridge
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.R3.RowStdPres.standard_level_element_hat_eq_one (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (U : Set I.ι)
    (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r) (t : TupU I U)
    (k : (levEnv X.toD7.sp.X' L.βX (L.datXt t)).J) :
    Formalism.L2.Col.unipotentGroupBlockEmbedding (X.B.primes px) I.sel t.1 (Formalism.L2.Col.r_le_X' X.B.R)
                (eG.symm (rTup L.βX (L.datXt t) (Formalism.UG.bc (swapAE X.toD7) ((k : Bridge.Gf X.toD7.sp.X') : GL _ _)))) = 1 := by sorry
