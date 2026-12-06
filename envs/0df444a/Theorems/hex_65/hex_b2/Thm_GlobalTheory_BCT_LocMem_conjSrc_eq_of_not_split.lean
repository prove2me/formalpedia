-- Prove2me | Theorems.hex_65.hex_b2.Thm_GlobalTheory_BCT_LocMem_conjSrc_eq_of_not_split
-- name    : GlobalTheory.BCT.LocMem.conjSrc_eq_of_not_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:16:17.305056+00:00
-- url     : https://prove2.me/theorems/65b21f4f-5a2c-520b-876a-e1740503a694
-- title:
--   Loc Mem: conj Src eq of not split
-- statement:
--   The Loc Mem construction uses the conj Src eq of not split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdelicUnitaryPointLocalComponentMemLocalUn.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdelicUnitaryPointLocalComponentMemLocalUn.lean#L13-L30

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUn
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.LocMem
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.BCT.LocMem.conjSrc_eq_of_not_split (w : Pl E) (hw : ¬ IsSplitAt w) :
    conjSrc (IsCMField.complexConj E).toRingEquiv w = w := by sorry
