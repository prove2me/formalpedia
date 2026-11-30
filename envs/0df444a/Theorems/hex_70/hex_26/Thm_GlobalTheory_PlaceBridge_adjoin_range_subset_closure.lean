-- Prove2me | Theorems.hex_70.hex_26.Thm_GlobalTheory_PlaceBridge_adjoin_range_subset_closure
-- name    : GlobalTheory.PlaceBridge.adjoin_range_subset_closure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:10:02.726045+00:00
-- url     : https://prove2.me/theorems/7026222d-5540-5c45-aae0-1560e167d2d4
-- title:
--   Place Bridge: adjoin range subset closure
-- statement:
--   The Place Bridge construction uses the adjoin range subset closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalAdjoinRange.lean#L190-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalAdjoinRange.lean#L190-L203

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PlaceBridge
variable {l : ℕ} [Fact l.Prime]
variable {E : Type} [Field E] [NumberField E] (c : E →+* PadicAlgCl l)
omit [NumberField E]

theorem GlobalTheory.PlaceBridge.adjoin_range_subset_closure :
    (IntermediateField.adjoin ℚ_[l] (Set.range c) : Set (PadicAlgCl l)) ⊆ closure (Set.range c) := by sorry
