-- Prove2me | Theorems.hex_63.hex_9e.Thm_GlobalTheory_ResTr_tl_zero
-- name    : GlobalTheory.ResTr.tl_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:36:13.513544+00:00
-- url     : https://prove2.me/theorems/639e725e-c6a6-50b6-bd66-a18e72d47dc9
-- title:
--   Res Tr: tl zero
-- statement:
--   The Res Tr construction uses the tl zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L43-L46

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

theorem GlobalTheory.ResTr.tl_zero {n : ℕ} (M : Mt g (n + 1)) (i j : Fin 1) : tl 1 M i j = M 0 0 := by sorry
