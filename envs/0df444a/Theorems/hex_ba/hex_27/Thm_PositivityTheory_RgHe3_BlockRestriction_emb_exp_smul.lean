-- Prove2me | Theorems.hex_ba.hex_27.Thm_PositivityTheory_RgHe3_BlockRestriction_emb_exp_smul
-- name    : PositivityTheory.RgHe3.BlockRestriction.emb_exp_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:03:03.36239+00:00
-- url     : https://prove2.me/theorems/ba27be7d-7f0f-5b70-a831-2fd6de0db78a
-- title:
--   Block Restriction: emb exp smul
-- statement:
--   The Block Restriction construction uses the emb exp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L80-L82

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_9e.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_EmbeddingContinuity_BlockEmbedConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgHe3
open PositivityTheory.RgHe3.BlockRestriction
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
variable {n : ℕ}

theorem PositivityTheory.RgHe3.BlockRestriction.emb_exp_smul (e : Fin n ⊕ Unit ≃ Fin (n + 1)) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    emb e (NormedSpace.exp ((t : ℂ) • X)) = NormedSpace.exp ((t : ℂ) • blk0 e X) := by sorry
