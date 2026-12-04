-- Prove2me | Theorems.hex_61.hex_a8.Thm_GlobalTheory_SqTop_squareBottomHalfRankSum_le_halfRank
-- name    : GlobalTheory.SqTop.squareBottomHalfRankSum_le_halfRank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:38:36.544484+00:00
-- url     : https://prove2.me/theorems/61a87c31-ead4-5a5f-b9ed-5a48e3afd39f
-- title:
--   Sq Top: square Bottom Half Rank Sum le half Rank
-- statement:
--   The Sq Top construction uses the square Bottom Half Rank Sum le half Rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareBottomHalfRankSumLeHalfRank.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareBottomHalfRankSumLeHalfRank.lean#L18-L20

import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_da.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankSumLeHalfRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory GlobalTheory.SqTop

theorem GlobalTheory.SqTop.squareBottomHalfRankSum_le_halfRank (D : D7) (i j : ℕ) : h0 D i j ≤ halfRank D i j := by sorry
