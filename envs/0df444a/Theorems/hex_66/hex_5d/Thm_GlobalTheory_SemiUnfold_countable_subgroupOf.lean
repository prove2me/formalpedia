-- Prove2me | Theorems.hex_66.hex_5d.Thm_GlobalTheory_SemiUnfold_countable_subgroupOf
-- name    : GlobalTheory.SemiUnfold.countable_subgroupOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:51:03.976675+00:00
-- url     : https://prove2.me/theorems/665d2b06-fe5a-5f6c-ba32-3060ab2be393
-- title:
--   Semi Unfold: countable subgroup Of
-- statement:
--   The Semi Unfold construction uses the countable subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SemiUnfold.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SemiUnfold.lean#L137-L139

import Mathlib
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
import Definitions.hex_57.hex_d8.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SemiUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Unf.SemiFd GlobalTheory.SemiMean
open scoped Pointwise ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiUnfold
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.SemiUnfold.countable_subgroupOf (Γ P : Subgroup G) [Countable Γ] : Countable (Γ.subgroupOf P) := by sorry
