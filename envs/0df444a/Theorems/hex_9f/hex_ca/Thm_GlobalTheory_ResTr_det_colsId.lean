-- Prove2me | Theorems.hex_9f.hex_ca.Thm_GlobalTheory_ResTr_det_colsId
-- name    : GlobalTheory.ResTr.det_colsId
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:36:15.76956+00:00
-- url     : https://prove2.me/theorems/9fcaf670-192a-51e1-8a34-d259dc09fa95
-- title:
--   Res Tr: det cols Id
-- statement:
--   The Res Tr construction uses the det cols Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L147-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L147-L157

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

theorem GlobalTheory.ResTr.det_colsId {n : ℕ} (M : Mt g (n + 1)) (H : ColsId M) : M.det = M (Fin.last n) (Fin.last n) := by sorry
