-- Prove2me | Theorems.hex_49.hex_75.Thm_GlobalTheory_BCT_FinPtLoc_mem_finU
-- name    : GlobalTheory.BCT.FinPtLoc.mem_finU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:37:42.888703+00:00
-- url     : https://prove2.me/theorems/4975dc96-d642-5259-878a-f3a674ac121b
-- title:
--   Fin Pt Loc: mem fin U
-- statement:
--   The Fin Pt Loc construction uses the mem fin U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalComponentDefiniteUnitaryFinitePartEqLocalPo.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalComponentDefiniteUnitaryFinitePartEqLocalPo.lean#L58-L64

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

theorem GlobalTheory.BCT.FinPtLoc.mem_finU (γ : UE E n) : (⟨_, mem_UA γ⟩ : UA E n) ∈ finU E n := by sorry
