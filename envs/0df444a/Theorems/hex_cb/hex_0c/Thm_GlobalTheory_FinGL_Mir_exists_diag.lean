-- Prove2me | Theorems.hex_cb.hex_0c.Thm_GlobalTheory_FinGL_Mir_exists_diag
-- name    : GlobalTheory.FinGL.Mir.exists_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:13:59.953938+00:00
-- url     : https://prove2.me/theorems/cb0cac5a-8c5a-543f-8f59-df74afbdbf61
-- title:
--   Mir: exists diag
-- statement:
--   The Mir construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L353-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L353-L360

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

theorem GlobalTheory.FinGL.Mir.exists_diag (d : Fin n → F) (hd : ∀ i, d i ≠ 0) : ∃ g : GL (Fin n) F,
    (g : Matrix (Fin n) (Fin n) F) = Matrix.diagonal d ∧
    ∀ (s : GL (Fin n) F) i j, ((g⁻¹ * s * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (d i)⁻¹ * (s : Matrix (Fin n) (Fin n) F) i j * d j := by sorry
