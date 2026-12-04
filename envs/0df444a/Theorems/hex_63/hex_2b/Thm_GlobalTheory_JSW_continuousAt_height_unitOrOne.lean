-- Prove2me | Theorems.hex_63.hex_2b.Thm_GlobalTheory_JSW_continuousAt_height_unitOrOne
-- name    : GlobalTheory.JSW.continuousAt_height_unitOrOne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:38:32.955036+00:00
-- url     : https://prove2.me/theorems/632b7f6c-b4df-5194-b5dd-323c6cd1ff07
-- title:
--   JSW: continuous At height unit Or One
-- statement:
--   The JSW construction uses the continuous At height unit Or One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSmoothKernelRepresentation.lean#L29-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSmoothKernelRepresentation.lean#L29-L47

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSmoothKernelRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical MeasureTheory NumberField Topology
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.continuousAt_height_unitOrOne {x : Lie E a} (hx : x ∈ invSet E a) :
    ContinuousAt (fun y : Lie E a => height (unitOrOne y)) x := by sorry
