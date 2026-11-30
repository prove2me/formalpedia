-- Prove2me | Theorems.hex_b7.hex_60.Thm_GlobalTheory_BadShare_convCalc_isProj_compl
-- name    : GlobalTheory.BadShare.convCalc_isProj_compl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:36:10.8688+00:00
-- url     : https://prove2.me/theorems/b7607e81-60f4-46b7-9e43-57729c55f4b6
-- title:
--   Bad Share: conv Calc is Proj compl
-- statement:
--   The Bad Share construction uses the conv Calc is Proj compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GroupAlgebraOperatorConvolutionCalculus.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GroupAlgebraOperatorConvolutionCalculus.lean#L50-L56

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_96.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GroupAlgebraOperatorConvolutionCalculus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.BadShare.convCalc_isProj_compl (a : G → ℂ) (ha : IsProj a) : IsProj (dirac - a) := by sorry
