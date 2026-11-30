-- Prove2me | Theorems.hex_a1.hex_21.Thm_P2M_GlobalTheory_AnUnion_isAnalyticSubset_empty__f2b65b4a9792
-- name    : P2M_GlobalTheory_AnUnion_isAnalyticSubset_empty__f2b65b4a9792
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:25:28.844235+00:00
-- url     : https://prove2.me/theorems/a1211536-8408-4aa7-baa1-5494ecb228d5
-- title:
--   P2 M Global Theory An Union is Analytic Subset empty  f2b65b4a9792: P2 M Global Theory An Union is Analytic Subset empty  f2b65b4a9792
-- statement:
--   The P2 M Global Theory An Union is Analytic Subset empty  f2b65b4a9792 construction uses the P2 M Global Theory An Union is Analytic Subset empty  f2b65b4a9792 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnion.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnion.lean#L39-L44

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

theorem P2M_GlobalTheory_AnUnion_isAnalyticSubset_empty__f2b65b4a9792 (A : FinHolAtlas d X) : A.IsAnalyticSubset ∅ := by sorry

alias «GlobalTheory».«AnUnion».«isAnalyticSubset_empty'» := P2M_GlobalTheory_AnUnion_isAnalyticSubset_empty__f2b65b4a9792
