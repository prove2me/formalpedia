-- Prove2me | Theorems.hex_87.hex_a1.Thm_RootFieldNumerics_MS_det_head
-- name    : RootFieldNumerics.MS.det_head
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:15:29.500655+00:00
-- url     : https://prove2.me/theorems/87a1207a-7c8c-503f-b422-c4ce51c51345
-- title:
--   MS: det head
-- statement:
--   The MS construction uses the det head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L36-L40

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.MS

theorem RootFieldNumerics.MS.det_head {N k : ℕ} {α : Type} [Fintype α] [DecidableEq α] (hd : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ)
    (e : α ≃ {a : Fin N // (a : ℕ) < k}) :
    (gramHead hd k g).det = ((gramOf hd g).submatrix (fun a => (e a).1) fun a => (e a).1).det := by sorry
