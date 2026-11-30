-- Prove2me | Theorems.hex_52.hex_c5.Thm_GlobalTheory_ResTr_br_last
-- name    : GlobalTheory.ResTr.br_last
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:36:09.012927+00:00
-- url     : https://prove2.me/theorems/52c50417-be79-5e1e-ba05-d605553fed08
-- title:
--   Res Tr: br last
-- statement:
--   The Res Tr construction uses the br last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L33-L36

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

theorem GlobalTheory.ResTr.br_last {n : ℕ} (M : Mt g (n + 1)) (i j : Fin 1) : br n 1 M i j = M (Fin.last n) (Fin.last n) := by sorry
