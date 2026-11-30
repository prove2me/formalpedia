-- Prove2me | Theorems.hex_cc.hex_42.Thm_GlobalTheory_ResTr_mirSet_last_iff
-- name    : GlobalTheory.ResTr.mirSet_last_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:36:09.405022+00:00
-- url     : https://prove2.me/theorems/cc423ff2-6189-5691-8081-36b403bf38e9
-- title:
--   Res Tr: mir Set last iff
-- statement:
--   The Res Tr construction uses the mir Set last iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L67-L81

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_3f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetAverageEqHarishChandraRestricti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
open GlobalTheory GlobalTheory.ResTr
variable {g : ℕ} [Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders

theorem GlobalTheory.ResTr.mirSet_last_iff {n : ℕ} (h : Gn g (n + 1)) :
    mirSet (Pi.single (Fin.last n) 1) false h ↔ ColsId (h : Mt g (n + 1)) := by sorry
