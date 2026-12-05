-- Prove2me | Theorems.hex_bf.hex_75.Thm_GlobalTheory_BCT_HSupp_toSub_cLoc_val
-- name    : GlobalTheory.BCT.HSupp.toSub_cLoc_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:05:32.622023+00:00
-- url     : https://prove2.me/theorems/bf759b22-e95b-5d06-a686-9a8643a657e0
-- title:
--   HSupp: to Sub c Loc val
-- statement:
--   The HSupp construction uses the to Sub c Loc val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteProductOfLocalFunctionsUnitaryNeZero.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteProductOfLocalFunctionsUnitaryNeZero.lean#L17-L20

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorTestFamilyPreservesLevelForms
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUn
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCharpolyOfTestFunctionNeZeroRegularPlac
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_89.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProductOfLocalFunctionsUnitaryNeZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.HSupp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.HSupp.toSub_cLoc_val (hE : Unr E) (w : Pl E) (x : finU E n) :
    ((toSub (UL n w) (cLoc w (x : UA E n)) : UL n w) : GLw n w) = cLoc w (x : UA E n) := by sorry
