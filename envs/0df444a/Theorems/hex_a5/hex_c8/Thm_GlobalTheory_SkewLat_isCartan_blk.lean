-- Prove2me | Theorems.hex_a5.hex_c8.Thm_GlobalTheory_SkewLat_isCartan_blk
-- name    : GlobalTheory.SkewLat.isCartan_blk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:05:08.580464+00:00
-- url     : https://prove2.me/theorems/a5c8110e-6dac-56cb-8524-48b02a57340b
-- title:
--   Skew Lat: is Cartan blk
-- statement:
--   The Skew Lat construction uses the is Cartan blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridSquareSkewSumSpaceIsSkewHermitianSelfDual.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridSquareSkewSumSpaceIsSkewHermitianSelfDual.lean#L33-L36

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPairLat
import Definitions.hex_dc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignaturePosSmulBlockDiagonalReindexStatement
import Definitions.hex_20.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCartanInvolutionHermitianSmulBlockDiagonalReinStatement
import Definitions.hex_6d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemPolarizationIdealOfMemConjStatement
import Definitions.hex_ea.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeLatticeBlockDirectSumScaledStatement
import Definitions.hex_06.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBlockSumSelfDualTraceSkewFormStatement
import Definitions.hex_98.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridSquareSkewSumSpaceIsSkewHermitianSelfDual
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_98.hex_cf.Thm_GlobalTheory_CartanBlocks_isCartan_blk
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ alpha beta Num skewGram blk conjU)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SkewLat

theorem GlobalTheory.SkewLat.isCartan_blk {a b d : ℕ} (e : Fin a ⊕ Fin b ≃ Fin d) (GA sA : Matrix (Fin a) (Fin a) ℂ)
    (GB sB : Matrix (Fin b) (Fin b) ℂ) {κ : ℝ} (hκ : 0 < κ) (hA : IsCartanInv GA sA) (hB : IsCartanInv GB sB) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsCartan ((κ : ℂ) • blk e GA GB) ((blk e sA sB).map conj) := by sorry
