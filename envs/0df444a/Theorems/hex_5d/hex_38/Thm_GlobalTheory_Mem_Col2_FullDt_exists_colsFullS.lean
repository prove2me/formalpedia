-- Prove2me | Theorems.hex_5d.hex_38.Thm_GlobalTheory_Mem_Col2_FullDt_exists_colsFullS
-- name    : GlobalTheory.Mem.Col2.FullDt.exists_colsFullS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:02:04.933018+00:00
-- url     : https://prove2.me/theorems/5d38da32-0eae-51a0-86da-594c0611b1c4
-- title:
--   Full Dt: exists cols Full S
-- statement:
--   The Full Dt construction uses the exists cols Full S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFullHermitianColumnsTrueColumns.lean#L139-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFullHermitianColumnsTrueColumns.lean#L139-L158

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_e5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormOneIntegralIffConjugateValuationsEqStatement
import Definitions.hex_11.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalNormOneClassEqFiniteAdelicDetClassStatement
import Definitions.hex_90.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerNormOneFiniteAdeleDetClassStatement
import Definitions.hex_d7.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevelStatement
import Definitions.hex_2a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotMemUnderLevelPrimesStatement
import Definitions.hex_69.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimesReferenceTupleEqEmptyStatement
import Definitions.hex_56.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullHermitianColumnsTrueColumns
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG Formalism.L2.Forms GlobalTheory.Mem.Col2.TC
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X)
variable (l : I.Laws) (Z : TC.Later B (I.cols l)) (C : ColsTiedSym (I.rec7 l Z))

theorem GlobalTheory.Mem.Col2.FullDt.exists_colsFullS : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (C : ColsTiedSym (I.rec7 l Z)) (g : Formalism.L2.Herm.SymmetricGroupCompatibility (I.rec7 l Z) C.herm.base), I.StdC l Z C → Formalism.L2.Herm.VolumeCompatible (I.rec7 l Z) → ∃ Fu : ColsFullS C, HEq Fu.1.g g ∧ I.StdDt l Z Fu.1.base.dt := by sorry
