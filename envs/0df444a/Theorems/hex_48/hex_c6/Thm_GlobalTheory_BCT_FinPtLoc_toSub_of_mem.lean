-- Prove2me | Theorems.hex_48.hex_c6.Thm_GlobalTheory_BCT_FinPtLoc_toSub_of_mem
-- name    : GlobalTheory.BCT.FinPtLoc.toSub_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:38:01.711586+00:00
-- url     : https://prove2.me/theorems/48c61ad8-5c7b-57bc-b36f-885b69d2e550
-- title:
--   Fin Pt Loc: to Sub of mem
-- statement:
--   The Fin Pt Loc construction uses the to Sub of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalComponentDefiniteUnitaryFinitePartEqLocalPo.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalComponentDefiniteUnitaryFinitePartEqLocalPo.lean#L55-L56

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_3a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentDefiniteUnitaryFinitePartEqLocalPo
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
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.FinPtLoc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.FinPtLoc.toSub_of_mem {G : Type} [Group G] (H : Subgroup G) (g : G) (h : g ∈ H) : toSub H g = ⟨g, h⟩ := by sorry
