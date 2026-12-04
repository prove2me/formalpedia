-- Prove2me | Theorems.hex_50.hex_05.Thm_GlobalTheory_T_squareBottomPairs_small_reference_tuple
-- name    : GlobalTheory.T.squareBottomPairs_small_reference_tuple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:47:12.42543+00:00
-- url     : https://prove2.me/theorems/50057fb6-5192-5512-8430-070508320ec7
-- title:
--   T: square Bottom Pairs small reference tuple
-- statement:
--   The T construction uses the square Bottom Pairs small reference tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareBottomPairsSmallReferenceTupleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareBottomPairsSmallReferenceTupleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomPairsSmallReferenceTuple
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_5a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomPairsSmallReferenceTupleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.SqTop GlobalTheory.NormSum Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.squareBottomPairs_small_reference_tuple : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {μ₀ : T}, L.Is μ₀ → ∀ (G : GridData L sc) (δ t0 : ℂ) (Q : ℕ) (P P' : Pair D ⊤ δ t0 Q) (i j : Fin D.R.m) 𝔪, IsBottom G μ₀ i j 𝔪 P P' → P.Small (bigN D) (maxWt D sc.cGap) ∧ P'.Small (bigN D) (maxWt D sc.cGap) := by sorry
