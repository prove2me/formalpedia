-- Prove2me | Theorems.hex_9d.hex_1c.Thm_GlobalTheory_T_refined_box_disjoint_cover
-- name    : GlobalTheory.T.refined_box_disjoint_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:44:23.6803+00:00
-- url     : https://prove2.me/theorems/9d1c7251-ce9a-597e-9183-f4f1238fb085
-- title:
--   T: refined box disjoint cover
-- statement:
--   The T construction uses the refined box disjoint cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RefinedBoxDisjointCoverStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RefinedBoxDisjointCoverStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCover
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_e1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.refined_box_disjoint_cover : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [Fintype D] (ϖ : kˣ), IsUnif ϖ → ∀ (r r' : A → D → ℕ), (∀ i j, r i j ≤ r' i j) → ∃ S : Finset (Matrix A D k), ∀ C : Matrix A D k, ebox ϖ C r = (⋃ x ∈ S, ebox ϖ (C + x) r') ∧ (↑S : Set (Matrix A D k)).PairwiseDisjoint (fun x => ebox ϖ (C + x) r') := by sorry
