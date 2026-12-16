-- Prove2me | Theorems.hex_75.hex_26.Thm_GlobalTheory_UPel_HT_ES_exists_submodule_killed_card_eq_pow
-- name    : GlobalTheory.UPel.HT.ES.exists_submodule_killed_card_eq_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:05.247301+00:00
-- url     : https://prove2.me/theorems/75263299-8348-5e86-9d4e-0b1524a87661
-- title:
--   ES: exists submodule killed card eq pow
-- statement:
--   The ES construction uses the exists submodule killed card eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftSystemRealStructure.lean#L114-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftSystemRealStructure.lean#L114-L142

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_3d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSystemRealStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES

theorem GlobalTheory.UPel.HT.ES.exists_submodule_killed_card_eq_pow : ∀ (R : Type) [CommRing R] (w : Ideal R), w.IsMaximal → 0 < Nat.card (R ⧸ w) → ∀ (M : Type) [AddCommGroup M] [Module R M] [Finite M] (j : ℕ), Nat.card (R ⧸ w) ^ j ≤ Nat.card {x : M // ∀ a ∈ w, a • x = 0} → ∃ K : Submodule R M, (∀ x ∈ K, ∀ a ∈ w, a • x = 0) ∧ Nat.card K = Nat.card (R ⧸ w) ^ j := by sorry
