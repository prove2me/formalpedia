-- Prove2me | Theorems.hex_d5.hex_8f.Thm_GlobalTheory_FinGL_Mir_edgeSum_add
-- name    : GlobalTheory.FinGL.Mir.edgeSum_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:35:35.587266+00:00
-- url     : https://prove2.me/theorems/d58f0025-5bb9-5c06-bcbb-cbb483bf378f
-- title:
--   Mir: edge Sum add
-- statement:
--   The Mir construction uses the edge Sum add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L298-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L298-L312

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

theorem GlobalTheory.FinGL.Mir.edgeSum_add (Ed Ed' : Fin n → Fin n → Prop) [DecidableRel Ed] [DecidableRel Ed'] (a m : Fin n) (h0 : ¬ Ed a m)
    (h : ∀ i j, Ed' i j ↔ Ed i j ∨ (i = a ∧ j = m)) (x : GL (Fin n) F) :
    edgeSum Ed x + (x : Matrix (Fin n) (Fin n) F) a m = edgeSum Ed' x := by sorry
