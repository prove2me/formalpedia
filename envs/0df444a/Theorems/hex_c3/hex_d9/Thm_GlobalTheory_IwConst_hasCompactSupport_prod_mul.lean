-- Prove2me | Theorems.hex_c3.hex_d9.Thm_GlobalTheory_IwConst_hasCompactSupport_prod_mul
-- name    : GlobalTheory.IwConst.hasCompactSupport_prod_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:04:13.562323+00:00
-- url     : https://prove2.me/theorems/c3d95aa6-eed0-5a24-a5bb-fb51d8b1e457
-- title:
--   Iw Const: has Compact Support prod mul
-- statement:
--   The Iw Const construction uses the has Compact Support prod mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VagueLimitRescaledMeasuresProd.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VagueLimitRescaledMeasuresProd.lean#L37-L43

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VagueLimitRescaledMeasuresProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConst
open Filter Topology

theorem GlobalTheory.IwConst.hasCompactSupport_prod_mul {V W : Type} [MetricSpace V] [MetricSpace W] {a : V → ℝ} {b : W → ℝ}
    (ha : HasCompactSupport a) (hb : HasCompactSupport b) :
    HasCompactSupport (fun z : V × W => a z.1 * b z.2) := by sorry
