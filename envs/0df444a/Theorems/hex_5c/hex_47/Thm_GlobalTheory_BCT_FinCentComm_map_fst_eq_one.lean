-- Prove2me | Theorems.hex_5c.hex_47.Thm_GlobalTheory_BCT_FinCentComm_map_fst_eq_one
-- name    : GlobalTheory.BCT.FinCentComm.map_fst_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:43:34.800913+00:00
-- url     : https://prove2.me/theorems/5c476b08-6c7d-5e39-8d94-69bbec61d433
-- title:
--   Fin Cent Comm: map fst eq one
-- statement:
--   The Fin Cent Comm construction uses the map fst eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerRegularRationalPointFiniteAdelicComm.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerRegularRationalPointFiniteAdelicComm.lean#L70-L78

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_3a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentDefiniteUnitaryFinitePartEqLocalPo
import Definitions.hex_2b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerRegularRationalPointFiniteAdelicComm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.FinCentComm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.FinCentComm.map_fst_eq_one (a : finU E n) : ((a : UA E n) : GA E n).val.map (FinPtLoc.fstA E) = 1 := by sorry
