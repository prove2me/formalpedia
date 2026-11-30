-- Prove2me | Theorems.hex_4c.hex_3c.Thm_GlobalTheory_RestDegree_rest_bounds
-- name    : GlobalTheory.RestDegree.rest_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:38:44.395625+00:00
-- url     : https://prove2.me/theorems/4c3ccd77-ed93-5fea-bec9-ce6332ee33d1
-- title:
--   Rest Degree: rest bounds
-- statement:
--   The Rest Degree construction uses the rest bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeightRestDegreeAfterGapsBounds.lean#L73-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeightRestDegreeAfterGapsBounds.lean#L73-L93

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KappaRowsEntriesLeSizes
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqF
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightRestDegreeAfterGapsBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
noncomputable section
open GlobalTheory GlobalTheory.RestDegree

theorem GlobalTheory.RestDegree.rest_bounds (A : ℕ → ℝ) (hA : Antitone A) (h0 : ∀ i, 0 ≤ A i) (n q : ℕ) :
    0 ≤ (∑ i ∈ Finset.range (n + 1 + q), A i) - ((n : ℝ) + 1) * (A n - A (n + 1)) ∧
    (∑ i ∈ Finset.range (n + 1 + q), A i) - ((n : ℝ) + 1) * (A n - A (n + 1)) ≤
      ((n : ℝ) + 1) * (A 0 - A n) + ((n : ℝ) + 1 + q) * A (n + 1) := by sorry
