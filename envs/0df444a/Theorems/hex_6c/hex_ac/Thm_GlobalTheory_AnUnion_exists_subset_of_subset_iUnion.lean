-- Prove2me | Theorems.hex_6c.hex_ac.Thm_GlobalTheory_AnUnion_exists_subset_of_subset_iUnion
-- name    : GlobalTheory.AnUnion.exists_subset_of_subset_iUnion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:00:06.534929+00:00
-- url     : https://prove2.me/theorems/6cac9e2e-1c8a-42f7-abcb-fa9d1b8845c3
-- title:
--   An Union: exists subset of subset i Union
-- statement:
--   The An Union construction uses the exists subset of subset i Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnion.lean#L53-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnion.lean#L53-L71

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAnalyticInFiniteUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AnUnion
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
variable {d : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.AnUnion.exists_subset_of_subset_iUnion : ∀ (d : ℕ) (X : Type) [TopologicalSpace X]
    (At : FinHolAtlas d X) (C : Set X) (r : ℕ) (Zs : Fin r → Set X),
    IsIrreducibleAnalytic At C → (∀ i, At.IsAnalyticSubset (Zs i)) → C ⊆ ⋃ i, Zs i →
    ∃ i, C ⊆ Zs i := by sorry
