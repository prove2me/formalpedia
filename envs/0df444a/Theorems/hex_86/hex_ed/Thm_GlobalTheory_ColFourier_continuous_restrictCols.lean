-- Prove2me | Theorems.hex_86.hex_ed.Thm_GlobalTheory_ColFourier_continuous_restrictCols
-- name    : GlobalTheory.ColFourier.continuous_restrictCols
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:43:27.164719+00:00
-- url     : https://prove2.me/theorems/86edbe6d-b743-57f0-b268-d0453d2c95b3
-- title:
--   Col Fourier: continuous restrict Cols
-- statement:
--   The Col Fourier construction uses the continuous restrict Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasurePreservingPiCurry.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasurePreservingPiCurry.lean#L60-L61

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.ColFourier
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A C : Type*} [Fintype A] [DecidableEq C]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [Fintype A]

theorem GlobalTheory.ColFourier.continuous_restrictCols (P : Finset C) : Continuous (restrictCols (k := k) (A := A) P) := by sorry
