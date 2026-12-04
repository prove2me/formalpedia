-- Prove2me | Theorems.hex_70.hex_cb.Thm_GlobalTheory_T_archimedean_smooth_kernel_representation
-- name    : GlobalTheory.T.archimedean_smooth_kernel_representation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:36.291096+00:00
-- url     : https://prove2.me/theorems/70cb54e9-3a37-5062-8a0b-972051357548
-- title:
--   T: archimedean smooth kernel representation
-- statement:
--   The T construction uses the archimedean smooth kernel representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSmoothKernelRepresentationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSmoothKernelRepresentationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSmoothKernelRepresentation
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_ea.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSmoothKernelRepresentationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.archimedean_smooth_kernel_representation : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (f : GlobalTheory.CuspRep.Lie E a → ℂ), GlobalTheory.JSW.IsTestInf f → GlobalTheory.JSW.IsRapidInf (volume : Measure (GlobalTheory.CuspRep.Lie E a)) f (fun x : GlobalTheory.CuspRep.Lie E a => if h : IsUnit (Matrix.of x) then h.unit else (1 : GL (Fin a) (GlobalTheory.CuspRep.Cinf E))) ∧ ∀ F : GlobalTheory.CuspRep.GA E a → ℂ, GlobalTheory.JSW.smoothInf f F = GlobalTheory.JSW.kerInf (volume : Measure (GlobalTheory.CuspRep.Lie E a)) f (fun x : GlobalTheory.CuspRep.Lie E a => if h : IsUnit (Matrix.of x) then h.unit else (1 : GL (Fin a) (GlobalTheory.CuspRep.Cinf E))) F := by sorry
