-- Prove2me | Theorems.hex_92.hex_e1.Thm_GlobalTheory_DblVacSplitConj_swapM_conj_cols
-- name    : GlobalTheory.DblVacSplitConj.swapM_conj_cols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:20:56.953516+00:00
-- url     : https://prove2.me/theorems/92e1f971-bb7e-5f01-8fd9-431261f1beb1
-- title:
--   Dbl Vac Split Conj: swap M conj cols
-- statement:
--   The Dbl Vac Split Conj construction uses the swap M conj cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLatticeDoubleVector.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLatticeDoubleVector.lean#L48-L57

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Definitions.hex_9c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagMemDoubledVacuumLatticeStabilizer
import Definitions.hex_c7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLatticeDoubleVector
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacSplitConj
open GlobalTheory.DblVac Matrix
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
variable {A : Type} [CommRing A] {d : ℕ}

theorem GlobalTheory.DblVacSplitConj.swapM_conj_cols {a b : A} (ha : a * a = a) (hb : b * b = b) (hab : a * b = 0) (K : Matrix (Fin d) (Fin d) A)
    (hK : (1 - (a + b)) • (K - 1) = 0) :
    (swapM d a b * fromBlocks K 0 0 1 * swapM d a b) ⬝ₘ fromRows (1 : Matrix (Fin d) (Fin d) A) 1 =
      fromRows (1 : Matrix (Fin d) (Fin d) A) 1 ⬝ₘ (1 + a • (K - 1)) := by sorry
