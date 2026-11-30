-- Prove2me | Theorems.hex_a7.hex_c2.Thm_GlobalTheory_CodimDual_trace_mem_iff
-- name    : GlobalTheory.CodimDual.trace_mem_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:52:25.9289+00:00
-- url     : https://prove2.me/theorems/a7c2f3d4-ab82-5083-888e-0470cc8b97fa
-- title:
--   Codim Dual: trace mem iff
-- statement:
--   The Codim Dual construction uses the trace mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L71-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L71-L94

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
variable {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [CharZero (IsLocalRing.ResidueField A)]
variable (F K : Type) [Field F] [Field K] [Algebra A F] [IsFractionRing A F] [Algebra B K] [IsFractionRing B K]
  [Algebra F K] [Algebra A K] [IsScalarTower A F K] [IsScalarTower A B K] [FiniteDimensional F K]
  [Algebra.IsSeparable F K]
omit [CharZero (IsLocalRing.ResidueField A)]

theorem GlobalTheory.CodimDual.trace_mem_iff (z : K) :
    (∀ b : B, Algebra.trace F K (z * algebraMap B K b) ∈ (algebraMap A F).range) ↔
      ∀ d ∈ differentIdeal A B, ∃ c : B, algebraMap B K c = z * algebraMap B K d := by sorry
