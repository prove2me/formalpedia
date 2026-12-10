-- Prove2me | Theorems.hex_cc.hex_29.Thm_GlobalTheory_LocSW_Lin_eq_zero_of_trace
-- name    : GlobalTheory.LocSW.Lin.eq_zero_of_trace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:08:27.125632+00:00
-- url     : https://prove2.me/theorems/cc29588d-12b5-5d2d-805a-2c2ceb003cfb
-- title:
--   Lin: eq zero of trace
-- statement:
--   The Lin construction uses the eq zero of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L43-L52

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Theorems.hex_ea.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_eq_zero_of_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.LocSW GlobalTheory.LocSW.Lin
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] {c : A →ₐ[k] A} {δ : A} {β ν κ : Type} [Fintype β]
  [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ] {JB : Matrix β β A} [Invertible (2 : k)]

theorem GlobalTheory.LocSW.Lin.eq_zero_of_trace (h : IsQuad c δ) {z : A} (hz : ∀ a, Algebra.trace k A (a * z) = 0) : z = 0 := by sorry
