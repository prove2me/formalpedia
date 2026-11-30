-- Prove2me | Theorems.hex_5e.hex_72.Thm_GlobalTheory_Orb_isTempered_of_memLp_two
-- name    : GlobalTheory.Orb.isTempered_of_memLp_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:14:54.001874+00:00
-- url     : https://prove2.me/theorems/5e722e3a-4e2b-50ea-8e6e-b7ae964bb231
-- title:
--   Orb: is Tempered of mem Lp two
-- statement:
--   The Orb construction uses the is Tempered of mem Lp two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L237-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L237-L244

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
variable {H n : Type} [Group H] [TopologicalSpace H] [Fintype n] [DecidableEq n]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable [MeasurableSpace H]
variable [CompleteSpace V] [CompleteSpace W]
variable {ι : H →* Matrix n n ℂ} {μ : Measure H} {π : H →* (V →L[ℂ] V)} [BorelSpace H]
omit [CompleteSpace V]

theorem GlobalTheory.Orb.isTempered_of_memLp_two (hπ : IsUnitaryRep π) {v : V} (hv : v ≠ 0)
    (h : MemLp (fun g => ⟪v, π g v⟫_ℂ) 2 μ) : IsTempered μ π := by sorry
