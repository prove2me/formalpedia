-- Prove2me | Theorems.hex_67.hex_c9.Thm_GlobalTheory_IntPair_Carry_xPlus
-- name    : GlobalTheory.IntPair.Carry.xPlus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T23:06:39.912329+00:00
-- url     : https://prove2.me/theorems/67c9ba9f-0177-43be-86f8-7acf18316c85
-- title:
--   Carry: x Plus
-- statement:
--   The Carry construction uses the x Plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SameRedEquivalence.lean#L143-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SameRedEquivalence.lean#L143-L144

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SymmetricFlagBasisVectorsApplyCentre
import Definitions.hex_7a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankLeFinrankInfPerpXPlus
import Definitions.hex_6a.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameRedEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntPair
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.SA Module
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] {H : HermSpace K V} {r : ℕ}
variable {F F' F'' F₁ G' G'' : FlagD H r} {Λ Λ₁ : Submodule R V} {g : R} {β β₁ s s₁ s₂ : V ≃ₗ[K] V}
variable [FiniteDimensional K V]
omit [FiniteDimensional K V]
open GlobalTheory.IntPair.Carry

theorem GlobalTheory.IntPair.Carry.xPlus (h : Carry s F F₁) (x : V) : s x ∈ xPlus F₁ ↔ x ∈ xPlus F := by sorry
