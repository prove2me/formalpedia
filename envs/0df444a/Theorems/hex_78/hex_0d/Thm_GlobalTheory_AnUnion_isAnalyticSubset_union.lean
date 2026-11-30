-- Prove2me | Theorems.hex_78.hex_0d.Thm_GlobalTheory_AnUnion_isAnalyticSubset_union
-- name    : GlobalTheory.AnUnion.isAnalyticSubset_union
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:21.242288+00:00
-- url     : https://prove2.me/theorems/780db838-d106-581f-9f0c-efa69ec506dd
-- title:
--   An Union: is Analytic Subset union
-- statement:
--   The An Union construction uses the is Analytic Subset union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnion.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnion.lean#L9-L37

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

theorem GlobalTheory.AnUnion.isAnalyticSubset_union {A : FinHolAtlas d X} {S T : Set X} (hS : A.IsAnalyticSubset S)
    (hT : A.IsAnalyticSubset T) : A.IsAnalyticSubset (S ∪ T) := by sorry
