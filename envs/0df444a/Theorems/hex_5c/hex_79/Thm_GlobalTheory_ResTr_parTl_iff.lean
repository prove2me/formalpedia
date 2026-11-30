-- Prove2me | Theorems.hex_5c.hex_79.Thm_GlobalTheory_ResTr_parTl_iff
-- name    : GlobalTheory.ResTr.parTl_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:36:13.527965+00:00
-- url     : https://prove2.me/theorems/5c79d36e-067a-5fc3-ba1b-d5d4c414d00e
-- title:
--   Res Tr: par Tl iff
-- statement:
--   The Res Tr construction uses the par Tl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L103-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L103-L123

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

theorem GlobalTheory.ResTr.parTl_iff {n : ℕ} (M : Mt g (n + 1)) : (InPar n M ∧ tl n M = 1) ↔ ColsId M := by sorry
