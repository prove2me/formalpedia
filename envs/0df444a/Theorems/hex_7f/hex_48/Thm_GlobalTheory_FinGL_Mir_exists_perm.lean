-- Prove2me | Theorems.hex_7f.hex_48.Thm_GlobalTheory_FinGL_Mir_exists_perm
-- name    : GlobalTheory.FinGL.Mir.exists_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:13:58.101128+00:00
-- url     : https://prove2.me/theorems/7f486977-4081-577a-9906-b2895847bbca
-- title:
--   Mir: exists perm
-- statement:
--   The Mir construction uses the exists perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L335-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L335-L350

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

theorem GlobalTheory.FinGL.Mir.exists_perm (σ : Equiv.Perm (Fin n)) : ∃ g : GL (Fin n) F,
    (∀ a j, (g : Matrix (Fin n) (Fin n) F) a j = if a = σ j then 1 else 0) ∧
    ∀ (s : GL (Fin n) F) i j, ((g⁻¹ * s * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (s : Matrix (Fin n) (Fin n) F) (σ i) (σ j) := by sorry
