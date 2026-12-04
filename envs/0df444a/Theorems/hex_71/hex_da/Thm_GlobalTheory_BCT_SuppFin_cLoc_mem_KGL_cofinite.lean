-- Prove2me | Theorems.hex_71.hex_da.Thm_GlobalTheory_BCT_SuppFin_cLoc_mem_KGL_cofinite
-- name    : GlobalTheory.BCT.SuppFin.cLoc_mem_KGL_cofinite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:52.737891+00:00
-- url     : https://prove2.me/theorems/71da05c2-a4ca-54b9-95a0-6d737c2f21cf
-- title:
--   Supp Fin: c Loc mem KGL cofinite
-- statement:
--   The Supp Fin construction uses the c Loc mem KGL cofinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteUnitaryLocalComponentMemIntegralGLCofini.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteUnitaryLocalComponentMemIntegralGLCofini.lean#L9-L41

import Mathlib
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_4d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryLocalComponentMemIntegralGLCofini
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
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.SuppFin

theorem GlobalTheory.BCT.SuppFin.cLoc_mem_KGL_cofinite : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (y : UA E n),
    ∀ᶠ w in cofinite, cLoc w y ∈ GlobalTheory.LFun.KGL w n := by sorry
