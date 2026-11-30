-- Prove2me | Theorems.hex_bf.hex_78.Thm_GlobalTheory_RunDepth_plOf_bijective_card
-- name    : GlobalTheory.RunDepth.plOf_bijective_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:05:32.6827+00:00
-- url     : https://prove2.me/theorems/bf78b746-1a43-5460-b71f-e921b73e13d5
-- title:
--   Run Depth: pl Of bijective card
-- statement:
--   The Run Depth construction uses the pl Of bijective card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RealPlaceLabelBijectiveCardEqF.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RealPlaceLabelBijectiveCardEqF.lean#L11-L31

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open GlobalTheory.RunDepth GlobalTheory.CharDepth
open GlobalTheory GlobalTheory.RunDepth

theorem GlobalTheory.RunDepth.plOf_bijective_card (D : D7) :
    Function.Bijective (plOf D) ∧ Fintype.card D.what₂.Tau = D.R.f := by sorry
