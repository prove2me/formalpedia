-- Prove2me | Theorems.hex_67.hex_2a.Thm_GlobalTheory_FinGL_Mir_unip_mul_entry_exc
-- name    : GlobalTheory.FinGL.Mir.unip_mul_entry_exc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:02.411459+00:00
-- url     : https://prove2.me/theorems/672a7384-cdad-52cc-9745-b0edea2b518e
-- title:
--   Mir: unip mul entry exc
-- statement:
--   The Mir construction uses the unip mul entry exc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L252-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L252-L267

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

theorem GlobalTheory.FinGL.Mir.unip_mul_entry_exc {x y : GL (Fin n) F} (hx : x ∈ unip F n) (hy : y ∈ unip F n) {i e j : Fin n} (hie : i < e)
    (hej : e < j) (hmid : ∀ l, i < l → l < j → l ≠ e →
      (x : Matrix (Fin n) (Fin n) F) i l * (y : Matrix (Fin n) (Fin n) F) l j = 0) :
    ((x * y : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (x : Matrix (Fin n) (Fin n) F) i j + (y : Matrix (Fin n) (Fin n) F) i j +
        (x : Matrix (Fin n) (Fin n) F) i e * (y : Matrix (Fin n) (Fin n) F) e j := by sorry
