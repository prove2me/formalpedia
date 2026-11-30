-- Prove2me | Theorems.hex_65.hex_3f.Thm_GlobalTheory_BadCount_lvlIdem_apply_of_mem_eig
-- name    : GlobalTheory.BadCount.lvlIdem_apply_of_mem_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:27:28.063345+00:00
-- url     : https://prove2.me/theorems/653f062b-9a95-533a-b49d-1e15f5210d95
-- title:
--   Bad Count: lvl Idem apply of mem eig
-- statement:
--   The Bad Count construction uses the lvl Idem apply of mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankCharacterEigenspaceInfKerLe.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankCharacterEigenspaceInfKerLe.lean#L11-L23

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_89.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeIdempotentLeOfEmbedsInRegularStatement
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_0f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCharacterEigenspaceInfKerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open GlobalTheory GlobalTheory.BadCount

theorem GlobalTheory.BadCount.lvlIdem_apply_of_mem_eig {Γ V : Type} [Group Γ] [Fintype Γ] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Γ V) (Hb : Subgroup Γ) (lam : Hb →* ℂˣ) (x : V) (hx : x ∈ eig ρ Hb lam) :
    ρ.asAlgebraHom (Formalism.L2.DIV.lvlIdem Hb lam) x = x := by sorry
