-- Prove2me | Theorems.hex_95.hex_8c.Thm_GlobalTheory_Orb_conv_mem_SB
-- name    : GlobalTheory.Orb.conv_mem_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:14:10.895428+00:00
-- url     : https://prove2.me/theorems/958c75a4-9a9c-541f-8268-d9c4e84c4ec6
-- title:
--   Orb: conv mem SB
-- statement:
--   The Orb construction uses the conv mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L49-L54

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterProps
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate ContDiff InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {f f' f'' : G → ℂ}
variable [MeasurableSpace G] {μ : Measure G}

theorem GlobalTheory.Orb.conv_mem_SB (h : f ∈ SB G) (h' : f' ∈ SB G) : conv μ f f' ∈ SB G := by sorry
