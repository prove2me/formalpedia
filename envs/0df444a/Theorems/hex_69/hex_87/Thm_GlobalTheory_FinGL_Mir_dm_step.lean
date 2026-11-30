-- Prove2me | Theorems.hex_69.hex_87.Thm_GlobalTheory_FinGL_Mir_dm_step
-- name    : GlobalTheory.FinGL.Mir.dm_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:51.395171+00:00
-- url     : https://prove2.me/theorems/6987fc05-cb36-52f2-bc76-388d7f93a2a5
-- title:
--   Mir: dm step
-- statement:
--   The Mir construction uses the dm step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L387-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L387-L430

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

theorem GlobalTheory.FinGL.Mir.dm_step (hψ : ψ ≠ 1) (hU : unip F n ≤ P) (Ed : Fin n → Fin n → Prop) [DecidableRel Ed]
    (hE : ∀ i j, Ed i j → j.val = i.val + 1) {a e m : Fin n} (hae : a < e) (hem : e < m) :
    dm π ψ (pat F n a e e m) (fun u => edgeSum Ed u + (u : Matrix (Fin n) (Fin n) F) a m) =
      dm π ψ (pat F n a (e + 1) (e + 1) m) (fun u => edgeSum Ed u + (u : Matrix (Fin n) (Fin n) F) a m) := by sorry
