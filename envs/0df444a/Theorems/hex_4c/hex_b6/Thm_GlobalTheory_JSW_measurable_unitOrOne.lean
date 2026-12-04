-- Prove2me | Theorems.hex_4c.hex_b6.Thm_GlobalTheory_JSW_measurable_unitOrOne
-- name    : GlobalTheory.JSW.measurable_unitOrOne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:17.912458+00:00
-- url     : https://prove2.me/theorems/4cb6ce0e-faf4-58c2-8df6-ed1efc8e0409
-- title:
--   JSW: measurable unit Or One
-- statement:
--   The JSW construction uses the measurable unit Or One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSmoothKernelRepresentation.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSmoothKernelRepresentation.lean#L23-L27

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

theorem GlobalTheory.JSW.measurable_unitOrOne : Measurable fun x : Lie E a => (unitOrOne x : Matrix (Fin a) (Fin a) (Cinf E)) := by sorry
