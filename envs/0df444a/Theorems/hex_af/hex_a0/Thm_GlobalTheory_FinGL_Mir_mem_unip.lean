-- Prove2me | Theorems.hex_af.hex_a0.Thm_GlobalTheory_FinGL_Mir_mem_unip
-- name    : GlobalTheory.FinGL.Mir.mem_unip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:07:44.876592+00:00
-- url     : https://prove2.me/theorems/afa0e52e-7d72-4b6c-abf6-ba0e2884e8e4
-- title:
--   Mir: mem unip
-- statement:
--   The Mir construction uses the mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L248-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L248-L249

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
variable {F : Type} [Field F] [Fintype F] {n : ℕ}
omit [Fintype F]

theorem GlobalTheory.FinGL.Mir.mem_unip {u : GL (Fin n) F} : u ∈ unip F n ↔ (∀ i j : Fin n, j < i → (u : Matrix (Fin n) (Fin n) F) i j = 0) ∧
    ∀ i, (u : Matrix (Fin n) (Fin n) F) i i = 1 := by sorry
