-- Prove2me | Theorems.hex_d2.hex_af.Thm_GlobalTheory_FinGL_Mir_dm_sym_succ
-- name    : GlobalTheory.FinGL.Mir.dm_sym_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:51.168306+00:00
-- url     : https://prove2.me/theorems/d2afad43-2ef9-529e-9563-eff2413bbb3f
-- title:
--   Mir: dm sym succ
-- statement:
--   The Mir construction uses the dm sym succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L452-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L452-L470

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

theorem GlobalTheory.FinGL.Mir.dm_sym_succ (hψ : ψ ≠ 1) (hU : unip F n ≤ P) {a m : Fin n} {c : ℕ} (h : m.val = a.val + 1 + c) :
    dm π ψ (pat F n 0 0 (a + 1) m) (edgeSum (symEdge (a.val + 1) c)) =
      dm π ψ (pat F n 0 0 (a + 1) m) (fun u => edgeSum (cutEdge m) u + (u : Matrix (Fin n) (Fin n) F) a m) := by sorry
