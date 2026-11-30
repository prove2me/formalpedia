-- Prove2me | Theorems.hex_b4.hex_af.Thm_GlobalTheory_ShinPsiRec_mem_stab_low_iff
-- name    : GlobalTheory.ShinPsiRec.mem_stab_low_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:08:36.727807+00:00
-- url     : https://prove2.me/theorems/b4af1ffd-037d-4862-b047-2b75312a39cd
-- title:
--   Shin Psi Rec: mem stab low iff
-- statement:
--   The Shin Psi Rec construction uses the mem stab low iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFunctionCharpolyGLHarishChandraRecursio.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFunctionCharpolyGLHarishChandraRecursio.lean#L19-L35

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEqui
import Definitions.hex_e4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ParabolicInductionTrivialPreservesVirtualCharact
import Definitions.hex_ec.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct GlobalTheory.ParabVirt
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ShinPsiRec
variable {F : Type} [Field F]

theorem GlobalTheory.ShinPsiRec.mem_stab_low_iff (a n : ℕ) (x : GL (Fin n) F) : x ∈ stab (low (F := F) a n) ↔ InPar a x := by sorry
