-- Prove2me | Theorems.hex_68.hex_14.Thm_GlobalTheory_Orb_hasCompactSupport_conv
-- name    : GlobalTheory.Orb.hasCompactSupport_conv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:14:57.204239+00:00
-- url     : https://prove2.me/theorems/68145854-bad4-5c0b-bd9c-d268a6e23337
-- title:
--   Orb: has Compact Support conv
-- statement:
--   The Orb construction uses the has Compact Support conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L46-L47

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

theorem GlobalTheory.Orb.hasCompactSupport_conv (hc : HasCompactSupport f) (hc' : HasCompactSupport f') :
    HasCompactSupport (conv μ f f') := by sorry
