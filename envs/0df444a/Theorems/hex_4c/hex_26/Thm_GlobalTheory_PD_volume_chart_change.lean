-- Prove2me | Theorems.hex_4c.hex_26.Thm_GlobalTheory_PD_volume_chart_change
-- name    : GlobalTheory.PD.volume_chart_change
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:11.436246+00:00
-- url     : https://prove2.me/theorems/4c2603b8-fbf8-5b61-86a9-994c55d467aa
-- title:
--   PD: volume chart change
-- statement:
--   The PD construction uses the volume chart change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeChartChange.lean#L110-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeChartChange.lean#L110-L139

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeChartChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open KaehlerDifferential GlobalTheory.CechDR
open GlobalTheory GlobalTheory.PD

theorem GlobalTheory.PD.volume_chart_change (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F]
    [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F) (h : IsFinCover k K x)
    (i : Fin (d + 1)) : ∃ ε : ℤˣ, (ExteriorAlgebra.ιMulti K d fun j => D k K (algebraMap F K (x (i.succAbove j) / x i))) =
      ε • algebraMap F K (∏ j, x j / x i) • vol0 k K x := by sorry
