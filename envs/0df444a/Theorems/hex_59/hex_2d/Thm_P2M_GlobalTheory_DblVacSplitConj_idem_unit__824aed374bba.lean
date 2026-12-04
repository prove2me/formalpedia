-- Prove2me | Theorems.hex_59.hex_2d.Thm_P2M_GlobalTheory_DblVacSplitConj_idem_unit__824aed374bba
-- name    : P2M_GlobalTheory_DblVacSplitConj_idem_unit__824aed374bba
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:30:33.946897+00:00
-- url     : https://prove2.me/theorems/592d9a97-5cd8-53af-80b6-9f198aa903ff
-- title:
--   P2 M Global Theory Dbl Vac Split Conj idem unit  824aed374bba: P2 M Global Theory Dbl Vac Split Conj idem unit  824aed374bba
-- statement:
--   The P2 M Global Theory Dbl Vac Split Conj idem unit  824aed374bba construction uses the P2 M Global Theory Dbl Vac Split Conj idem unit  824aed374bba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLatticeDoubleVector.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLatticeDoubleVector.lean#L59-L63

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Definitions.hex_9c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagMemDoubledVacuumLatticeStabilizer
import Definitions.hex_c7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLatticeDoubleVector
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

theorem P2M_GlobalTheory_DblVacSplitConj_idem_unit__824aed374bba {a : A} (ha : a * a = a) (K L : Matrix (Fin d) (Fin d) A) (h : K * L = 1) :
    (1 + a • (K - 1)) * (1 + a • (L - 1)) = 1 := by sorry

alias «GlobalTheory».«DblVacSplitConj».«idem_unit'» := P2M_GlobalTheory_DblVacSplitConj_idem_unit__824aed374bba
