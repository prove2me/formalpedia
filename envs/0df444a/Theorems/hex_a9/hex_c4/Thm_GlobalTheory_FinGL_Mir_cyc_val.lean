-- Prove2me | Theorems.hex_a9.hex_c4.Thm_GlobalTheory_FinGL_Mir_cyc_val
-- name    : GlobalTheory.FinGL.Mir.cyc_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:46.866337+00:00
-- url     : https://prove2.me/theorems/a9c47e76-ac17-524c-8671-b7ae3f51a587
-- title:
--   Mir: cyc val
-- statement:
--   The Mir construction uses the cyc val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L486-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L486-L490

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {P : Subgroup (GL (Fin n) F)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ P V) {ψ : AddChar F ℂ}
variable [FiniteDimensional ℂ V]

theorem GlobalTheory.FinGL.Mir.cyc_val (a b : Fin n) (h : a ≤ b) (i : Fin n) :
    (a.val ≤ i.val ∧ i.val < b.val ∧ (cyc a b h i).val = i.val + 1) ∨ (i.val = b.val ∧ (cyc a b h i).val = a.val) ∨
      ((i.val < a.val ∨ b.val < i.val) ∧ (cyc a b h i).val = i.val) := by sorry
