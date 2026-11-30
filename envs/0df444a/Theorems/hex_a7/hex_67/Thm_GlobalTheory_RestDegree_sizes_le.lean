-- Prove2me | Theorems.hex_a7.hex_67.Thm_GlobalTheory_RestDegree_sizes_le
-- name    : GlobalTheory.RestDegree.sizes_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:38.929262+00:00
-- url     : https://prove2.me/theorems/a7677ad6-4a85-535b-99de-b47847fd3ae9
-- title:
--   Rest Degree: sizes le
-- statement:
--   The Rest Degree construction uses the sizes le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeightRestDegreeAfterGapsBounds.lean#L230-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeightRestDegreeAfterGapsBounds.lean#L230-L243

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
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (j : ℕ)
include Tp

theorem GlobalTheory.RestDegree.sizes_le : L.Sc ≤ 2 * (numOf D L).Sc ∧ L.etaSz ≤ 2 * (numOf D L).eta ∧ (D.R.k : ℝ) ≤ (numOf D L).Sc := by sorry
